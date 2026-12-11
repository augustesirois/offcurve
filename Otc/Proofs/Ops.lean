import Otc.Proofs.Sum
import Otc.Proofs.Tactic

/-!
# What each instruction does when it succeeds

One lemma per instruction or outside action: if it returns `.ok s'`, every check it makes held, and
`s'` is exactly the stated update. Every later proof starts from these.
-/

namespace Otc

theorem make_ok {s s' : State} {seller : Wallet} {i : Nat} {mint : Mint} {amount price rent : Nat}
    {expiry : Option Nat} {taker : Option Wallet}
    (h : make s seller i mint amount price rent expiry taker = .ok s') :
    ∃ b, s.offer i = none ∧ 0 < amount ∧ 0 < price ∧ amount < u64Limit ∧ price < u64Limit ∧
      rentMin ≤ rent ∧ s.tok seller mint = some b ∧ amount ≤ b ∧ rent ≤ s.sol seller ∧
      rentOk (s.sol seller - rent) = true ∧
      s' = setOffer (setSol (setTok s seller mint (some (b - amount))) seller (s.sol seller - rent)) i
        (some { seller, mint, amount, price, sold := 0, vault := amount, rent, expiry, taker, paid := 0 }) := by
  cases ho : s.offer i with
  | some _ => rw [make, ho] at h; cases h
  | none =>
  rw [make, ho] at h; dsimp only at h
  peel h as h1
  peel h as h2
  peel h as h3
  cases hb : s.tok seller mint with
  | none => rw [hb] at h; cases h
  | some b =>
  rw [hb] at h; dsimp only at h
  peel h as h4
  peel h as h5
  peel h as h6
  cases h
  exact ⟨b, rfl, h1.1, h1.2, h2.1, h2.2, h3, rfl, h4, h5, h6, rfl⟩

theorem take_ok {cfg : Config} {s s' : State} {buyer : Wallet} {i : Nat} {mint : Mint} {qty maxPay : Nat}
    (h : take cfg s buyer i mint qty maxPay = .ok s') :
    ∃ o bt, s.offer i = some o ∧ mint = o.mint ∧ buyer ≠ o.seller ∧ mayTake o.taker buyer = true ∧
      live o.expiry s.now = true ∧ 0 < qty ∧ qty ≤ o.amount - o.sold ∧
      cost o qty + fee cfg (cost o qty) ≤ maxPay ∧ s.tok buyer o.mint = some bt ∧
      cost o qty + fee cfg (cost o qty) ≤ s.sol buyer ∧
      rentOk (s.sol buyer - (cost o qty + fee cfg (cost o qty))) = true ∧
      rentOk (s.sol o.seller + cost o qty) = true ∧ qty ≤ o.vault ∧ bt + qty < u64Limit ∧
      s' = setFee (setOffer (setTok (setSol (setSol s buyer (s.sol buyer - (cost o qty + fee cfg (cost o qty))))
              o.seller (s.sol o.seller + cost o qty)) buyer o.mint (some (bt + qty))) i
              (some { o with sold := o.sold + qty, vault := o.vault - qty, paid := o.paid + cost o qty }))
            (s.feeBox + fee cfg (cost o qty)) := by
  cases ho : s.offer i with
  | none => rw [take, ho] at h; cases h
  | some o =>
  rw [take, ho] at h; dsimp only at h
  peel h as h1
  peel h as h2
  peel h as h3
  peel h as h4
  peel h as h5
  peel h as h6
  peel h as h7
  cases hb : s.tok buyer o.mint with
  | none => rw [hb] at h; cases h
  | some bt =>
  rw [hb] at h; dsimp only at h
  peel h as h8
  peel h as h9
  peel h as h10
  peel h as h11
  peel h as h12
  cases h
  exact ⟨o, bt, rfl, (by first | exact h1 | exact Decidable.of_not_not h1), h2, h3, h4, h5, h6, h7, hb, h8, h9, h10, h11, h12, rfl⟩

theorem cancel_ok {s s' : State} {signer : Wallet} {i : Nat} (h : cancel s signer i = .ok s') :
    ∃ o b, s.offer i = some o ∧ signer = o.seller ∧ s.tok o.seller o.mint = some b ∧
      b + o.vault < u64Limit ∧ rentOk (s.sol o.seller + o.rent) = true ∧
      s' = setOffer (setSol (setTok s o.seller o.mint (some (b + o.vault))) o.seller
        (s.sol o.seller + o.rent)) i none := by
  cases ho : s.offer i with
  | none => rw [cancel, ho] at h; cases h
  | some o =>
  rw [cancel, ho] at h; dsimp only at h
  peel h as h1
  cases hb : s.tok o.seller o.mint with
  | none => rw [hb] at h; cases h
  | some b =>
  rw [hb] at h; dsimp only at h
  peel h as h2
  peel h as h3
  cases h
  exact ⟨o, b, rfl, (by first | exact h1 | exact Decidable.of_not_not h1), hb, h2, h3, rfl⟩

theorem sweep_ok {cfg : Config} {s s' : State} {a : Nat} (h : sweep cfg s a = .ok s') :
    a ≤ s.feeBox ∧ rentOk (s.sol cfg.feeWallet + a) = true ∧
      s' = setFee (setSol s cfg.feeWallet (s.sol cfg.feeWallet + a)) (s.feeBox - a) := by
  rw [sweep] at h
  peel h as h0
  peel h as h1
  cases h
  exact ⟨h0, h1, rfl⟩

theorem solTransfer_ok {s s' : State} {src dst : Wallet} {a : Nat} (h : solTransfer s src dst a = .ok s') :
    src ≠ dst ∧ a ≤ s.sol src ∧ rentOk (s.sol src - a) = true ∧ rentOk (s.sol dst + a) = true ∧
      s' = setSol (setSol s src (s.sol src - a)) dst (s.sol dst + a) := by
  rw [solTransfer] at h
  peel h as h1
  peel h as h2
  peel h as h3
  cases h
  exact ⟨h1, h2, h3.1, h3.2, rfl⟩

theorem tokTransfer_ok {s s' : State} {src dst : Wallet} {m : Mint} {a : Nat}
    (h : tokTransfer s src dst m a = .ok s') :
    ∃ bs bd, src ≠ dst ∧ s.tok src m = some bs ∧ s.tok dst m = some bd ∧ a ≤ bs ∧ bd + a < u64Limit ∧
      s' = setTok (setTok s src m (some (bs - a))) dst m (some (bd + a)) := by
  rw [tokTransfer] at h
  peel h as h1
  cases hs : s.tok src m with
  | none => rw [hs] at h; cases h
  | some bs =>
  cases hd : s.tok dst m with
  | none => rw [hs, hd] at h; cases h
  | some bd =>
  rw [hs, hd] at h; dsimp only at h
  peel h as h2
  peel h as h3
  cases h
  exact ⟨bs, bd, h1, rfl, rfl, h2, h3, rfl⟩

theorem donateTok_ok {s s' : State} {src : Wallet} {i a : Nat} (h : donateTok s src i a = .ok s') :
    ∃ o bs, s.offer i = some o ∧ s.tok src o.mint = some bs ∧ a ≤ bs ∧ o.vault + a < u64Limit ∧
      s' = setOffer (setTok s src o.mint (some (bs - a))) i (some { o with vault := o.vault + a }) := by
  cases ho : s.offer i with
  | none => rw [donateTok, ho] at h; cases h
  | some o =>
  rw [donateTok, ho] at h; dsimp only at h
  cases hb : s.tok src o.mint with
  | none => rw [hb] at h; cases h
  | some bs =>
  rw [hb] at h; dsimp only at h
  peel h as h1
  peel h as h2
  cases h
  exact ⟨o, bs, rfl, hb, h1, h2, rfl⟩

theorem donateRent_ok {s s' : State} {src : Wallet} {i a : Nat} (h : donateRent s src i a = .ok s') :
    ∃ o, s.offer i = some o ∧ a ≤ s.sol src ∧ rentOk (s.sol src - a) = true ∧
      s' = setOffer (setSol s src (s.sol src - a)) i (some { o with rent := o.rent + a }) := by
  cases ho : s.offer i with
  | none => rw [donateRent, ho] at h; cases h
  | some o =>
  rw [donateRent, ho] at h; dsimp only at h
  peel h as h1
  peel h as h2
  cases h
  exact ⟨o, rfl, h1, h2, rfl⟩

theorem donateFee_ok {s s' : State} {src : Wallet} {a : Nat} (h : donateFee s src a = .ok s') :
    a ≤ s.sol src ∧ rentOk (s.sol src - a) = true ∧
      s' = setFee (setSol s src (s.sol src - a)) (s.feeBox + a) := by
  rw [donateFee] at h
  peel h as h1
  peel h as h2
  cases h
  exact ⟨h1, h2, rfl⟩

theorem createTok_ok {s s' : State} {w : Wallet} {m : Mint} (h : createTok s w m = .ok s') :
    s.tok w m = none ∧ s' = setTok s w m (some 0) := by
  cases hb : s.tok w m with
  | none => rw [createTok, hb] at h; cases h; exact ⟨rfl, rfl⟩
  | some _ => rw [createTok, hb] at h; cases h

theorem closeTok_ok {s s' : State} {w : Wallet} {m : Mint} (h : closeTok s w m = .ok s') :
    s.tok w m = some 0 ∧ s' = setTok s w m none := by
  unfold closeTok at h
  split at h
  · rename_i hb; cases h; exact ⟨hb, rfl⟩
  · cases h

theorem tick_ok {s s' : State} {t : Nat} (h : tick s t = .ok s') : s.now ≤ t ∧ s' = setNow s t := by
  rw [tick] at h
  by_cases h1 : s.now ≤ t
  · rw [ite_eq_left h1] at h; cases h; exact ⟨h1, rfl⟩
  · rw [ite_eq_right h1] at h; cases h

end Otc
