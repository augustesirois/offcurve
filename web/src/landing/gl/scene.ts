import * as THREE from 'three'
import { buildShapes, rng } from './shapes'
import { voxelVert, voxelFrag, postVert, postFrag } from './shaders'

const hex = (h: string) => {
  const n = parseInt(h.slice(1), 16)
  return new THREE.Vector3(((n >> 16) & 255) / 255, ((n >> 8) & 255) / 255, (n & 255) / 255)
}

/** What the page drives: GSAP tweens these, the render loop reads them. */
export interface SceneState {
  morph: number
  x: number // object centre, as a fraction of the viewport width from the middle
  y: number // same, of the height (up is positive)
  scale: number
  ring: number
  ascii: number
  field: number
  intro: number
  spin: number // extra turns around Y
  tilt: number
}

const TRAIL = 20
const GLYPHS = ' .:-+x*%#@'

export class Scene {
  readonly state: SceneState = { morph: 0, x: 0.14, y: 0, scale: 1, ring: 1, ascii: 0, field: 1, intro: 0, spin: 0, tilt: 0 }
  private renderer: THREE.WebGLRenderer
  private camera = new THREE.PerspectiveCamera(30, 1, 1, 400)
  private scene = new THREE.Scene()
  private group = new THREE.Group()
  private mesh: THREE.Mesh
  private voxMat: THREE.ShaderMaterial
  private post: THREE.Mesh
  private postMat: THREE.ShaderMaterial
  private postScene = new THREE.Scene()
  private orth = new THREE.OrthographicCamera(-1, 1, 1, -1, 0, 1)
  private rt: THREE.WebGLRenderTarget
  private px = 3
  private dpr = 1
  private w = 1
  private h = 1
  private mouse = new THREE.Vector2(-9999, -9999) // css px
  private ndc = new THREE.Vector2(0, 0)
  private smooth = new THREE.Vector2(0, 0)
  private hasPointer = false
  private pointerAmt = 0
  private trail: { x: number; y: number; t: number }[] = []
  private shockStart = -10
  private shockAt = new THREE.Vector3()
  private drag = { on: false, x: 0, y: 0, vx: 0, vy: 0, rx: 0, ry: 0 }
  private raycaster = new THREE.Raycaster()
  private plane = new THREE.Plane(new THREE.Vector3(0, 0, 1), 0)
  private clock = new THREE.Clock()
  private running = true
  glitch = 0
  lensTarget = 1

  constructor(canvas: HTMLCanvasElement) {
    this.renderer = new THREE.WebGLRenderer({ canvas, antialias: false, alpha: false, powerPreference: 'high-performance' })
    this.renderer.setClearColor(0x000000, 0)
    this.renderer.autoClear = true
    this.camera.position.set(0, 0, 92)

    // voxels
    const shapes = buildShapes()
    const N = Math.max(...shapes.map((s) => s.length))
    const box = new THREE.BoxGeometry(1, 1, 1)
    const geo = new THREE.InstancedBufferGeometry()
    geo.index = box.index
    geo.setAttribute('position', box.getAttribute('position'))
    geo.setAttribute('normal', box.getAttribute('normal'))
    geo.instanceCount = N
    const rand = rng(7)
    shapes.forEach((shape, si) => {
      // sort by height (with a little noise) so a morph sweeps through the object
      const sorted = shape
        .map((v) => ({ v, k: v[1] + v[0] * 0.04 + (rand() - 0.5) * 3 }))
        .sort((a, b) => a.k - b.k)
        .map((o) => o.v)
      const arr = new Float32Array(N * 4)
      for (let i = 0; i < N; i++) {
        if (i < sorted.length) {
          const [x, y, z, k] = sorted[i]
          arr.set([x, y, z, k], i * 4)
        } else {
          // spare voxels hide inside a real one
          const [x, y, z] = sorted[Math.floor(rand() * sorted.length)]
          arr.set([x, y, z, 0], i * 4)
        }
      }
      geo.setAttribute(`aS${si}`, new THREE.InstancedBufferAttribute(arr, 4))
    })
    const r = new Float32Array(N * 4)
    for (let i = 0; i < N * 4; i++) r[i] = rand()
    geo.setAttribute('aRand', new THREE.InstancedBufferAttribute(r, 4))

    this.voxMat = new THREE.ShaderMaterial({
      vertexShader: voxelVert,
      fragmentShader: voxelFrag,
      uniforms: {
        uMorph: { value: 0 },
        uTime: { value: 0 },
        uIntro: { value: 0 },
        uPointer: { value: new THREE.Vector3(999, 999, 0) },
        uPointerAmt: { value: 0 },
        uShock: { value: new THREE.Vector4(0, 0, 0, 2) },
      },
    })
    this.mesh = new THREE.Mesh(geo, this.voxMat)
    this.mesh.frustumCulled = false
    this.group.add(this.mesh)
    this.scene.add(this.group)

    this.rt = new THREE.WebGLRenderTarget(4, 4, {
      minFilter: THREE.NearestFilter,
      magFilter: THREE.NearestFilter,
      depthBuffer: true,
    })

    this.postMat = new THREE.ShaderMaterial({
      vertexShader: postVert,
      fragmentShader: postFrag,
      depthTest: false,
      depthWrite: false,
      uniforms: {
        tScene: { value: this.rt.texture },
        tGlyphs: { value: this.glyphTexture() },
        uGlyphs: { value: GLYPHS.length },
        uRes: { value: new THREE.Vector2(1, 1) },
        uDpr: { value: 1 },
        uPx: { value: this.px },
        uTime: { value: 0 },
        uMouse: { value: new THREE.Vector2(-9999, -9999) },
        uLens: { value: 0 },
        uAscii: { value: 0 },
        uField: { value: 1 },
        uCenter: { value: new THREE.Vector2(0, 0) },
        uRingR: { value: 300 },
        uRing: { value: 1 },
        uGlitch: { value: 0 },
        uTrail: { value: Array.from({ length: TRAIL }, () => new THREE.Vector3(0, 0, 1)) },
        cPaper: { value: hex('#edebe5') },
        cInk: { value: hex('#0b0b0c') },
        cBlue: { value: hex('#2a22ff') },
        cBlue2: { value: hex('#8d88ff') },
        cMint: { value: hex('#19f5a6') },
        cGrey: { value: hex('#a9a7a0') },
      },
    })
    this.post = new THREE.Mesh(new THREE.PlaneGeometry(2, 2), this.postMat)
    this.post.frustumCulled = false
    this.postScene.add(this.post)

    this.resize()
    window.addEventListener('resize', () => this.resize())
    window.addEventListener('pointermove', (e) => this.onMove(e), { passive: true })
    window.addEventListener('pointerdown', (e) => this.onDown(e))
    window.addEventListener('pointerup', () => (this.drag.on = false))
    document.addEventListener('pointerleave', () => (this.hasPointer = false))
    document.addEventListener('visibilitychange', () => {
      this.running = !document.hidden
      if (this.running) this.clock.getDelta()
    })
    this.renderer.setAnimationLoop(() => this.frame())
  }

  /** Glyphs drawn once into a strip; re-drawn when the pixel font arrives. */
  private glyphTexture(): THREE.CanvasTexture {
    const S = 48
    const c = document.createElement('canvas')
    c.width = S * GLYPHS.length
    c.height = S
    const tex = new THREE.CanvasTexture(c)
    tex.minFilter = THREE.LinearFilter
    tex.magFilter = THREE.LinearFilter
    tex.generateMipmaps = false
    const draw = () => {
      const g = c.getContext('2d')!
      g.fillStyle = '#000'
      g.fillRect(0, 0, c.width, c.height)
      g.fillStyle = '#fff'
      g.font = `${S * 0.86}px "Departure Mono", ui-monospace, monospace`
      g.textAlign = 'center'
      g.textBaseline = 'middle'
      for (let i = 0; i < GLYPHS.length; i++) g.fillText(GLYPHS[i], i * S + S / 2, S / 2 + S * 0.04)
      tex.needsUpdate = true
    }
    draw()
    document.fonts?.load(`40px "Departure Mono"`).then(draw).catch(() => {})
    return tex
  }

  private resize() {
    this.w = window.innerWidth
    this.h = window.innerHeight
    this.dpr = Math.min(window.devicePixelRatio || 1, 1.5)
    this.px = this.w < 700 ? 2 : 3
    this.renderer.setPixelRatio(this.dpr)
    this.renderer.setSize(this.w, this.h, false)
    this.camera.aspect = this.w / this.h
    // keep the object a similar size on tall phones
    this.camera.position.z = this.w < 700 ? 150 : 92
    this.camera.updateProjectionMatrix()
    const rw = Math.ceil((this.w * this.dpr) / (this.px * this.dpr))
    const rh = Math.ceil((this.h * this.dpr) / (this.px * this.dpr))
    this.rt.setSize(rw, rh)
    const u = this.postMat.uniforms
    u.uRes.value.set(rw * this.px * this.dpr, rh * this.px * this.dpr)
    u.uDpr.value = this.dpr
    u.uPx.value = this.px
  }

  private onMove(e: PointerEvent) {
    this.hasPointer = e.pointerType === 'mouse' || e.pointerType === 'pen' || this.drag.on
    this.mouse.set(e.clientX, e.clientY)
    this.ndc.set((e.clientX / this.w) * 2 - 1, -(e.clientY / this.h) * 2 + 1)
    const now = performance.now()
    const last = this.trail[this.trail.length - 1]
    if (!last || Math.hypot(last.x - e.clientX, last.y - e.clientY) > 10) {
      this.trail.push({ x: e.clientX, y: e.clientY, t: now })
      if (this.trail.length > TRAIL) this.trail.shift()
    }
    if (this.drag.on) {
      const dx = e.clientX - this.drag.x, dy = e.clientY - this.drag.y
      this.drag.vy = dx * 0.006
      this.drag.vx = dy * 0.004
      this.drag.x = e.clientX
      this.drag.y = e.clientY
    }
  }

  private onDown(e: PointerEvent) {
    const t = e.target as HTMLElement
    if (t.closest('a, button, input, summary, label, .ticket, .term, .exit, .nav')) return
    this.drag = { ...this.drag, on: true, x: e.clientX, y: e.clientY }
    this.shock(e.clientX, e.clientY)
  }

  /** A ring through the object from a screen point. */
  shock(x: number, y: number) {
    const p = this.pointOnObject(x, y)
    if (!p) return
    this.shockAt.copy(p)
    this.shockStart = this.clock.elapsedTime
  }

  private pointOnObject(x: number, y: number): THREE.Vector3 | null {
    const ndc = new THREE.Vector2((x / this.w) * 2 - 1, -(y / this.h) * 2 + 1)
    this.raycaster.setFromCamera(ndc, this.camera)
    this.plane.constant = -this.group.position.z
    const hit = new THREE.Vector3()
    if (!this.raycaster.ray.intersectPlane(this.plane, hit)) return null
    return this.mesh.worldToLocal(hit)
  }

  /** The object's centre and radius on screen, in css px. */
  screenBounds(): { x: number; y: number; r: number } {
    const c = this.group.position.clone().project(this.camera)
    const e = this.group.position.clone().add(new THREE.Vector3(13 * this.group.scale.x, 0, 0)).project(this.camera)
    const x = ((c.x + 1) / 2) * this.w
    const y = ((1 - c.y) / 2) * this.h
    const ex = ((e.x + 1) / 2) * this.w
    return { x, y, r: Math.abs(ex - x) }
  }

  /** Dev: the light value under the object's centre, as the dither pass sees it. */
  probe(): number[] {
    this.frame()
    const b = this.screenBounds()
    const out = new Uint8Array(4)
    this.renderer.readRenderTargetPixels(this.rt, Math.floor(b.x / this.px), Math.floor((this.h - b.y) / this.px), 1, 1, out)
    return Array.from(out)
  }

  private frame() {
    if (!this.running) return
    const dt = Math.min(this.clock.getDelta(), 0.05)
    const t = this.clock.elapsedTime
    const s = this.state

    // place the object
    const vh = 2 * Math.tan(THREE.MathUtils.degToRad(this.camera.fov / 2)) * this.camera.position.z
    const vw = vh * this.camera.aspect
    this.group.position.set(s.x * vw, s.y * vh, 0)
    this.group.scale.setScalar(s.scale)

    this.smooth.lerp(this.ndc, 1 - Math.pow(0.001, dt))
    const d = this.drag
    d.ry += d.vy
    d.rx += d.vx
    d.vy *= Math.pow(0.04, dt)
    d.vx *= Math.pow(0.04, dt)
    d.rx *= Math.pow(0.2, dt)
    this.mesh.rotation.y = this.smooth.x * 0.5 + Math.sin(t * 0.4) * 0.38 + s.spin * Math.PI * 2 + d.ry
    this.mesh.rotation.x = -this.smooth.y * 0.32 + Math.sin(t * 0.33) * 0.12 - 0.12 + d.rx + s.tilt
    this.mesh.rotation.z = Math.sin(t * 0.27) * 0.03
    this.mesh.updateMatrixWorld()
    this.group.updateMatrixWorld()

    // cursor in the object's own space
    this.pointerAmt += ((this.hasPointer ? 1 : 0) - this.pointerAmt) * (1 - Math.pow(0.02, dt))
    const vu = this.voxMat.uniforms
    if (this.hasPointer) {
      const p = this.pointOnObject(this.mouse.x, this.mouse.y)
      if (p) vu.uPointer.value.copy(p)
    }
    vu.uPointerAmt.value = this.pointerAmt
    vu.uMorph.value = s.morph
    vu.uTime.value = t
    vu.uIntro.value = s.intro
    const st = (t - this.shockStart) * 0.9
    vu.uShock.value.set(this.shockAt.x, this.shockAt.y, 0, st)

    // post uniforms
    const pu = this.postMat.uniforms
    const k = this.dpr
    pu.uTime.value = t
    pu.uMouse.value.set(this.mouse.x * k, (this.h - this.mouse.y) * k)
    const lensGoal = this.hasPointer ? 64 * k * this.lensTarget : 0
    pu.uLens.value += (lensGoal - pu.uLens.value) * (1 - Math.pow(0.0005, dt))
    pu.uAscii.value = s.ascii
    pu.uField.value = s.field
    const b = this.screenBounds()
    pu.uCenter.value.set(b.x * k, (this.h - b.y) * k)
    pu.uRingR.value = b.r * 1.22 * k
    pu.uRing.value = s.ring
    this.glitch *= Math.pow(0.02, dt)
    pu.uGlitch.value = Math.min(this.glitch, 1)

    const now = performance.now()
    const tr = pu.uTrail.value as THREE.Vector3[]
    for (let i = 0; i < TRAIL; i++) {
      const p = this.trail[i]
      if (p) tr[i].set(p.x * k, (this.h - p.y) * k, Math.min((now - p.t) / 650, 1))
      else tr[i].set(0, 0, 1)
    }

    this.renderer.setRenderTarget(this.rt)
    this.renderer.render(this.scene, this.camera)
    this.renderer.setRenderTarget(null)
    this.renderer.render(this.postScene, this.orth)
  }
}
