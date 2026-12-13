// Pass 1 draws the voxels into a small target: R = light, G = mint, A = coverage.
// Pass 2 turns that into print: ordered dither in ink/blue/paper, ASCII cells under the cursor
// and in drifting patches, a ring of flickering blue blocks, a pixel trail and paper grain.

export const voxelVert = /* glsl */ `
attribute vec4 aS0; attribute vec4 aS1; attribute vec4 aS2; attribute vec4 aS3;
attribute vec4 aS4; attribute vec4 aS5; attribute vec4 aS6;
attribute vec4 aRand;
uniform float uMorph;
uniform float uTime;
uniform float uIntro;
uniform vec3 uPointer;
uniform float uPointerAmt;
uniform vec4 uShock;
varying vec3 vN;
varying float vMint;
varying float vInk;

void main() {
  vec4 S[7] = vec4[7](aS0, aS1, aS2, aS3, aS4, aS5, aS6);
  float m = clamp(uMorph, 0.0, 5.999);
  int i = int(floor(m));
  float f = m - float(i);
  vec4 A = S[i];
  vec4 B = S[i + 1];

  float delay = aRand.x * 0.42 + clamp((A.y + 12.0) / 24.0, 0.0, 1.0) * 0.22;
  float lf = smoothstep(delay, delay + 0.36, f);
  vec3 p = mix(A.xyz, B.xyz, lf);
  float s = mix(min(A.w, 1.0), min(B.w, 1.0), lf);
  float kind = lf < 0.5 ? A.w : B.w;
  float ink = step(2.5, kind);
  float mint = step(1.5, kind) * (1.0 - ink);

  vec3 dir = normalize(aRand.yzw * 2.0 - 1.0 + vec3(0.0, 0.0, 0.35));
  float fly = sin(lf * 3.14159);
  p += dir * fly * (3.0 + aRand.y * 9.0);

  // intro: voxels arrive from far away
  float il = smoothstep(aRand.x * 0.6, aRand.x * 0.6 + 0.4, uIntro);
  p = mix(p + dir * (40.0 + aRand.z * 60.0), p, il);
  s *= il;

  p.z += sin(uTime * 1.3 + aRand.x * 6.2831) * 0.12;

  // the cursor pushes voxels away
  vec3 d = p - uPointer;
  float dist = length(d.xy);
  float push = exp(-dist * dist / 22.0) * uPointerAmt;
  p += normalize(vec3(d.xy, 1.6) + 1e-4) * push * 5.0;

  // a click sends a ring through the object
  float r = uShock.w * 46.0;
  float wave = exp(-pow(length(p.xy - uShock.xy) - r, 2.0) / 6.0) * (1.0 - clamp(uShock.w, 0.0, 1.0));
  p.z += wave * 6.0;
  s *= 1.0 - wave * 0.4;

  vec3 pos = position * s * 0.92 + p;
  vN = normalize(normalMatrix * normal);
  vMint = max(mint, step(aRand.w, 0.018) * (1.0 - ink));
  vInk = ink;
  gl_Position = projectionMatrix * modelViewMatrix * vec4(pos, 1.0);
}
`

export const voxelFrag = /* glsl */ `
varying vec3 vN;
varying float vMint;
varying float vInk;
void main() {
  vec3 L = normalize(vec3(-0.55, 0.65, 0.55));
  float dif = max(dot(vN, L), 0.0);
  float rim = pow(1.0 - max(vN.z, 0.0), 3.0);
  float lum = 0.04 + dif * 0.95 + rim * 0.06;
  lum *= 1.0 - 0.9 * vInk;
  gl_FragColor = vec4(lum, vMint, 0.0, 1.0);
}
`

export const postVert = /* glsl */ `
varying vec2 vUv;
void main() { vUv = uv; gl_Position = vec4(position.xy, 0.0, 1.0); }
`

export const postFrag = /* glsl */ `
precision highp float;
uniform sampler2D tScene;
uniform sampler2D tGlyphs;
uniform float uGlyphs;
uniform vec2 uRes;
uniform float uDpr;
uniform float uPx;
uniform float uTime;
uniform vec2 uMouse;
uniform float uLens;
uniform float uAscii;
uniform float uField;
uniform vec2 uCenter;
uniform float uRingR;
uniform float uRing;
uniform float uGlitch;
uniform vec3 uTrail[20];
uniform vec3 cPaper; uniform vec3 cInk; uniform vec3 cBlue; uniform vec3 cBlue2; uniform vec3 cMint; uniform vec3 cGrey;

float hash(vec2 p) { p = fract(p * vec2(123.34, 456.21)); p += dot(p, p + 45.32); return fract(p.x * p.y); }
float noise(vec2 p) {
  vec2 i = floor(p), f = fract(p);
  f = f * f * (3.0 - 2.0 * f);
  return mix(mix(hash(i), hash(i + vec2(1, 0)), f.x), mix(hash(i + vec2(0, 1)), hash(i + vec2(1, 1)), f.x), f.y);
}
float bayer4(vec2 p) {
  p = mod(p, 4.0);
  float x = p.x, y = p.y;
  float b = 0.0;
  if (y < 1.0) b = x < 1.0 ? 0.0 : x < 2.0 ? 8.0 : x < 3.0 ? 2.0 : 10.0;
  else if (y < 2.0) b = x < 1.0 ? 12.0 : x < 2.0 ? 4.0 : x < 3.0 ? 14.0 : 6.0;
  else if (y < 3.0) b = x < 1.0 ? 3.0 : x < 2.0 ? 11.0 : x < 3.0 ? 1.0 : 9.0;
  else b = x < 1.0 ? 15.0 : x < 2.0 ? 7.0 : x < 3.0 ? 13.0 : 5.0;
  return (b + 0.5) / 16.0;
}
float glyph(float index, vec2 uv) {
  return texture2D(tGlyphs, vec2((index + uv.x) / uGlyphs, uv.y)).r;
}

void main() {
  vec2 frag = gl_FragCoord.xy;
  float tick = floor(uTime * 18.0);

  // scroll glitch: some rows slide sideways
  float cell = uPx * uDpr;
  float row = floor(frag.y / (cell * 5.0));
  float g = step(1.0 - uGlitch * 0.45, hash(vec2(row, tick)));
  frag.x += g * (hash(vec2(row, tick + 7.0)) - 0.5) * 160.0 * uGlitch * uDpr;

  vec3 col = cPaper;

  // ASCII grid
  float ac = 12.0 * uDpr;
  vec2 aCell = floor(frag / ac);
  vec2 aUv = fract(frag / ac);
  vec2 aCenter = (aCell + 0.5) * ac;

  // a faint field of x's drifting across the paper
  float fieldN = noise(aCell * 0.06 + vec2(uTime * 0.025, uTime * 0.01));
  float field = smoothstep(0.63, 0.67, fieldN) * uField;
  float fieldBand = smoothstep(0.64, 0.75, fieldN);
  if (field > 0.0) {
    float gi = mix(5.0, 6.0, step(0.5, fieldBand));
    col = mix(col, mix(cGrey, cInk, fieldBand * 0.6), glyph(gi, aUv) * field * 0.85);
  }

  // the ring of blue blocks around the object
  float bs = 22.0 * uDpr;
  vec2 bCell = floor(frag / bs);
  vec2 bc = (bCell + 0.5) * bs;
  float d = length((bc - uCenter) / vec2(uRingR, uRingR * 1.04));
  float band = 1.0 - smoothstep(0.0, 0.2, abs(d - 1.0));
  float bt = floor(uTime * 2.5);
  float pr = band * (0.05 + 0.75 * noise(bCell * 0.4 + bt * 0.37)) * uRing;
  float hb = hash(bCell + bt * 0.013);
  if (hb < pr) {
    // some blocks split into four, some are pale
    vec2 q = floor(fract(frag / bs) * 2.0);
    float sub = hash(bCell + q + 3.0);
    bool split = hash(bCell + 9.1) < 0.3;
    if (!split || sub < 0.6) col = hash(bCell + 5.7) < 0.14 ? cBlue2 : cBlue;
  }

  // the object, dithered
  vec2 dc = floor(frag / cell);
  vec4 sc = texture2D(tScene, (dc + 0.5) * cell / uRes);

  float lens = step(length(aCenter - uMouse), uLens);
  float asciiOn = max(lens, step(hash(aCell * 0.37), uAscii));

  if (asciiOn > 0.5) {
    vec4 sa = texture2D(tScene, aCenter / uRes);
    if (sa.a > 0.5) {
      float lum = clamp(sa.r, 0.0, 1.0);
      float gi = floor((1.0 - lum) * (uGlyphs - 2.0) + 1.5);
      vec3 gc = sa.g > 0.5 ? cMint : (lum < 0.28 ? cInk : cBlue);
      col = mix(cPaper, gc, glyph(gi, aUv));
    } else if (lens > 0.5) {
      col = mix(col, cBlue, glyph(1.0, aUv) * 0.6);
    }
  } else if (sc.a > 0.5) {
    float v = pow(clamp(sc.r, 0.0, 1.0), 1.35) * 2.0;
    float base = floor(v);
    float idx = base + step(bayer4(dc), v - base);
    col = idx < 0.5 ? cInk : (idx < 1.5 ? cBlue : cPaper);
    if (sc.g > 0.5) col = idx < 0.5 ? cInk : cMint;
  }

  // a trail of pixels behind the cursor
  float ts = 8.0 * uDpr;
  vec2 tCell = floor(frag / ts);
  vec2 tc = (tCell + 0.5) * ts;
  float heat = 0.0;
  for (int k = 0; k < 20; k++) {
    vec3 tr = uTrail[k];
    float age = tr.z;
    if (age >= 1.0) continue;
    float rr = (34.0 * uDpr) * (1.0 - age);
    heat = max(heat, (1.0 - age) * (1.0 - smoothstep(rr * 0.4, rr, length(tc - tr.xy))));
  }
  float th = hash(tCell + floor(uTime * 12.0) * 0.7);
  if (th < heat * 0.55) col = th < heat * 0.08 ? cMint : cBlue;

  // paper grain
  float gr = hash(floor(frag / uDpr) + tick * 1.7);
  col *= 0.955 + 0.06 * gr;
  col *= 0.985 + 0.025 * noise(frag * 0.003);

  gl_FragColor = vec4(col, 1.0);
}
`
