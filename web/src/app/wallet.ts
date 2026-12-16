import { getWallets } from '@wallet-standard/app'
import type { Wallet, WalletAccount } from '@wallet-standard/base'
import { PublicKey, Transaction, VersionedTransaction, type Keypair } from '@solana/web3.js'
import { conn } from './chain'

// Wallets that follow the Wallet Standard (Phantom, Solflare, Backpack and others) show up here by themselves.
import { CLUSTER } from '../shared/config'
const CHAIN = `solana:${CLUSTER}` as const
const KEY = 'offcurve.wallet'

type Listener = () => void

interface SignTx {
  signTransaction(...inputs: { account: WalletAccount; transaction: Uint8Array; chain?: string }[]): Promise<{ signedTransaction: Uint8Array }[]>
}
interface Connect { connect(input?: { silent?: boolean }): Promise<{ accounts: readonly WalletAccount[] }> }
interface Disconnect { disconnect(): Promise<void> }
interface Events { on(event: 'change', cb: (p: { accounts?: readonly WalletAccount[] }) => void): () => void }

class Wallets {
  list: Wallet[] = []
  wallet: Wallet | null = null
  account: WalletAccount | null = null
  private listeners = new Set<Listener>()
  private off: (() => void) | null = null
  private lastHash = ""

  constructor() {
    const api = getWallets()
    const refresh = () => {
      this.list = api.get().filter((w) => 'solana:signTransaction' in w.features && 'standard:connect' in w.features)
      this.emit()
    }
    api.on('register', refresh)
    api.on('unregister', refresh)
    refresh()
    // reconnect quietly to the wallet used last time
    const last = localStorage.getItem(KEY)
    if (last) {
      const tryLast = () => {
        const w = this.list.find((x) => x.name === last)
        if (w && !this.wallet) this.connect(w, true).catch(() => {})
      }
      tryLast()
      setTimeout(tryLast, 600)
    }
  }

  get publicKey(): PublicKey | null {
    return this.account ? new PublicKey(this.account.address) : null
  }

  onChange(l: Listener): () => void {
    this.listeners.add(l)
    return () => this.listeners.delete(l)
  }

  private emit() {
    this.listeners.forEach((l) => l())
  }

  async connect(w: Wallet, silent = false) {
    const res = await (w.features['standard:connect'] as Connect).connect(silent ? { silent: true } : undefined)
    const acc = res.accounts[0] ?? w.accounts[0]
    if (!acc) throw new Error('No account in this wallet.')
    this.wallet = w
    this.account = acc
    localStorage.setItem(KEY, w.name)
    this.off?.()
    const ev = w.features['standard:events'] as Events | undefined
    this.off = ev?.on('change', ({ accounts }) => {
      if (accounts) {
        this.account = accounts[0] ?? null
        if (!this.account) this.wallet = null
        this.emit()
      }
    }) ?? null
    this.emit()
  }

  async disconnect() {
    const d = this.wallet?.features['standard:disconnect'] as Disconnect | undefined
    await d?.disconnect().catch(() => {})
    this.off?.()
    this.wallet = null
    this.account = null
    localStorage.removeItem(KEY)
    this.emit()
  }

  /** Sign with the wallet first, then any extra keypairs (Phantom blocks transactions that arrive already
   *  signed by someone else, and may add its own instructions), send it and wait for it to land. */
  async send(tx: Transaction, extra: Keypair[] = [], onStage?: (s: string) => void): Promise<string> {
    if (!this.wallet || !this.account) throw new Error('Connect a wallet first.')
    const payer = new PublicKey(this.account.address)
    onStage?.('Preparing')
    // Two identical calls under one blockhash (buy the same amount twice in a row) make byte-identical
    // transactions, and the second is dropped as AlreadyProcessed. Wait for a fresh blockhash instead.
    let { blockhash, lastValidBlockHeight } = await conn.getLatestBlockhash('confirmed')
    for (let i = 0; blockhash === this.lastHash && i < 20; i++) {
      await new Promise((r) => setTimeout(r, 400))
      ;({ blockhash, lastValidBlockHeight } = await conn.getLatestBlockhash('confirmed'))
    }
    this.lastHash = blockhash
    tx.recentBlockhash = blockhash
    tx.feePayer = payer
    // catch the program's refusal before bothering the wallet
    // simulate the exact message the wallet will sign (a legacy Transaction would be re-simulated under
    // web3.js's cached blockhash, which can be the previous identical buy's: AlreadyProcessed)
    const sim = await conn.simulateTransaction(new VersionedTransaction(tx.compileMessage())).catch(() => null)
    const err = sim && 'value' in sim ? sim.value.err : null
    if (err) throw Object.assign(new Error(JSON.stringify(err)), { logs: sim?.value.logs ?? [] })
    onStage?.('Sign in your wallet')
    const bytes = tx.serialize({ requireAllSignatures: false, verifySignatures: false })
    const [out] = await (this.wallet.features['solana:signTransaction'] as SignTx).signTransaction({
      account: this.account, transaction: bytes, chain: CHAIN,
    })
    let raw: Uint8Array = out.signedTransaction
    if (extra.length) {
      // the wallet signed first: now the offer's own key signs what the wallet returned (if the wallet added
      // instructions, this signature covers them too)
      const back = Transaction.from(out.signedTransaction)
      if (!back.feePayer?.equals(payer)) throw new Error('The wallet changed who pays for this. Nothing was sent.')
      back.partialSign(...extra)
      raw = back.serialize()
    }
    onStage?.('Sending')
    const sig = await conn.sendRawTransaction(raw, { skipPreflight: false, maxRetries: 3 })
    onStage?.('Confirming')
    // Landed? A busy RPC doesn't end the wait, and before calling it expired we look once more, so a
    // transaction that landed is never reported as failed (which would invite a second, duplicate buy).
    const landed = async () => {
      const s = (await conn.getSignatureStatuses([sig], { searchTransactionHistory: true })).value[0]
      if (s?.err) throw Object.assign(new Error(JSON.stringify(s.err)), { logs: [] })
      return !!s && (s.confirmationStatus === 'confirmed' || s.confirmationStatus === 'finalized')
    }
    for (;;) {
      try {
        if (await landed()) return sig
        if ((await conn.getBlockHeight('confirmed')) > lastValidBlockHeight) {
          if (await landed()) return sig
          throw new Error('blockhash expired')
        }
      } catch (e) {
        if (e instanceof Error && (e.message === 'blockhash expired' || 'logs' in e)) throw e
      }
      await new Promise((r) => setTimeout(r, 900))
    }
  }
}

export const wallets = new Wallets()
