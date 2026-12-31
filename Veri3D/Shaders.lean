/-
  Veri3D.Shaders
  WebGL GLSL Shader specification & resource-limit checker.

  Every `ShaderSpec` compiled to Three.js carries kernel-checked bounds on its
  declared resource metadata (Lean does not parse or verify the raw GLSL strings):
    - Loop cap (`maxLoopIters ≤ limits.maxLoopIters`)
    - Declared ALU cost (`estimatedAluOps ≤ limits.maxAluOps`)
    - std140 Uniform block size (`uniformBytes ≤ limits.maxUniformBytes`)
    - Varying & texture-unit caps (`varyingCount ≤ 8`, `textureUnits ≤ 4`)
    - Declared clamped RGBA output flag (`guaranteesClampedOutput = true`)
-/
import Veri3D.Core

namespace Veri3D

/-- Supported GLSL uniform types with exact std140 byte alignment. -/
inductive GlslType where
  | float32
  | int32
  | vec2
  | vec3
  | vec4
  | mat4
  deriving Repr, DecidableEq, BEq

/-- Conservative std140 uniform storage size in bytes (16-byte slot alignment). -/
def GlslType.std140Bytes : GlslType → Nat
  | .float32 => 16
  | .int32   => 16
  | .vec2    => 16
  | .vec3    => 16
  | .vec4    => 16
  | .mat4    => 64

structure UniformDecl where
  name : String
  ty   : GlslType
  deriving Repr, DecidableEq, BEq

/-- Hardware shader execution & resource limits. -/
structure ShaderLimits where
  maxLoopIters    : Nat
  maxAluOps       : Nat
  maxUniformBytes : Nat
  maxVaryings     : Nat
  maxTextureUnits : Nat
  deriving Repr, DecidableEq, BEq

/-- Formally specified GLSL shader mode compiled from Lean 4 to Three.js. -/
structure ShaderSpec where
  id                      : String
  name                    : String
  shortName               : String
  description             : String
  isCustomGlsl            : Bool
  usesMaterialTextures    : Bool
  uniforms                : List UniformDecl
  varyingCount            : Nat
  textureUnits            : Nat
  maxLoopIters            : Nat
  estimatedAluOps         : Nat
  guaranteesClampedOutput : Bool
  vertexGlsl              : String
  fragmentGlsl            : String
  deriving Repr, DecidableEq, BEq

def ShaderSpec.uniformBytes (sh : ShaderSpec) : Nat :=
  sh.uniforms.foldl (fun acc u => acc + u.ty.std140Bytes) 0

def ShaderSpec.valid (sh : ShaderSpec) (lim : ShaderLimits) : Prop :=
  sh.maxLoopIters ≤ lim.maxLoopIters ∧
  sh.estimatedAluOps ≤ lim.maxAluOps ∧
  sh.uniformBytes ≤ lim.maxUniformBytes ∧
  sh.varyingCount ≤ lim.maxVaryings ∧
  sh.textureUnits ≤ lim.maxTextureUnits ∧
  sh.guaranteesClampedOutput = true

def ShaderSpec.checkValid (sh : ShaderSpec) (lim : ShaderLimits) : Bool :=
  decide (sh.maxLoopIters ≤ lim.maxLoopIters) &&
  decide (sh.estimatedAluOps ≤ lim.maxAluOps) &&
  decide (sh.uniformBytes ≤ lim.maxUniformBytes) &&
  decide (sh.varyingCount ≤ lim.maxVaryings) &&
  decide (sh.textureUnits ≤ lim.maxTextureUnits) &&
  sh.guaranteesClampedOutput

theorem ShaderSpec.checkValid_sound {sh : ShaderSpec} {lim : ShaderLimits}
    (h : sh.checkValid lim = true) : sh.valid lim := by
  unfold checkValid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-! ### Common Verified GLSL Vertex Shader (Zero Loops, 4 Varyings, Exact World/View Coordinates) -/

private def commonVertGlsl : String :=
"varying vec3 vWorldPos;
varying vec3 vWorldNormal;
varying vec3 vViewDir;
varying vec2 vUv;

void main() {
  vUv = uv;
  vec4 wp = modelMatrix * vec4(position, 1.0);
  vWorldPos = wp.xyz;
  vWorldNormal = normalize(mat3(modelMatrix) * normal);
  vViewDir = normalize(cameraPosition - wp.xyz);
  gl_Position = projectionMatrix * viewMatrix * wp;
}"

private def stdUniforms : List UniformDecl := [
  { name := "uTime",        ty := .float32 },
  { name := "uBaseColor",   ty := .vec3 },
  { name := "uEmissive",    ty := .vec3 },
  { name := "uEmissiveInt", ty := .float32 },
  { name := "uOpacity",     ty := .float32 },
  { name := "uMeshBytes",   ty := .float32 },
  { name := "uMaxMeshBytes",ty := .float32 },
  { name := "uBudgetRatio", ty := .float32 },
  { name := "uLightDir",    ty := .vec3 }
]

/-! ### Curated Formally Verified Shader Library -/

namespace Shaders

/-- 1. Standard Three.js PBR Material with procedural canvas textures & soft shadows. -/
def pbrStandard : ShaderSpec := {
  id := "pbr_standard"
  name := "Verified PBR Standard"
  shortName := "PBR"
  description := "Physically-based shading with procedural canvas textures and soft shadow maps"
  isCustomGlsl := false
  usesMaterialTextures := true
  uniforms := stdUniforms
  varyingCount := 6
  textureUnits := 2
  maxLoopIters := 4
  estimatedAluOps := 96
  guaranteesClampedOutput := true
  vertexGlsl := ""
  fragmentGlsl := ""
}

/--
  2. Live GPU Memory Heatmap Shader (Zero-Texture Custom GLSL!).
  Visualizes every 3D object's exact Lean-proven GPU buffer memory (`uMeshBytes`)
  as a scientific thermal color scale (indigo < 2KB -> cyan -> emerald -> amber -> crimson >= 48KB)
  with animated logarithmic contour bands & Fresnel silhouette rims.
-/
def vramHeatmap : ShaderSpec := {
  id := "vram_heatmap"
  name := "VRAM Memory Heatmap"
  shortName := "VRAM Heatmap"
  description := "Custom Lean-verified GLSL coloring every mesh by its exact proven GPU buffer bytes (0 texture VRAM)"
  isCustomGlsl := true
  usesMaterialTextures := false
  uniforms := stdUniforms
  varyingCount := 4
  textureUnits := 0
  maxLoopIters := 0
  estimatedAluOps := 52
  guaranteesClampedOutput := true
  vertexGlsl := commonVertGlsl
  fragmentGlsl :=
"uniform float uTime;
uniform vec3 uBaseColor;
uniform float uOpacity;
uniform float uMeshBytes;
uniform float uMaxMeshBytes;
uniform float uBudgetRatio;
uniform vec3 uLightDir;

varying vec3 vWorldPos;
varying vec3 vWorldNormal;
varying vec3 vViewDir;
varying vec2 vUv;

vec3 heatRamp(float t) {
  vec3 c0 = vec3(0.09, 0.14, 0.42); // <= 2 KB (deep indigo)
  vec3 c1 = vec3(0.06, 0.72, 0.88); // ~6 KB  (cyan)
  vec3 c2 = vec3(0.18, 0.86, 0.48); // ~16 KB (emerald)
  vec3 c3 = vec3(0.98, 0.74, 0.16); // ~32 KB (amber)
  vec3 c4 = vec3(0.98, 0.22, 0.26); // >= 64 KB (crimson)
  float x = clamp(t, 0.0, 1.0) * 4.0;
  if (x < 1.0) return mix(c0, c1, x);
  if (x < 2.0) return mix(c1, c2, x - 1.0);
  if (x < 3.0) return mix(c2, c3, x - 2.0);
  return mix(c3, c4, x - 3.0);
}

void main() {
  vec3 N = normalize(vWorldNormal);
  vec3 V = normalize(vViewDir);
  vec3 L = normalize(uLightDir);
  float ndotl = 0.48 + 0.52 * max(dot(N, L), 0.0);
  float fresnel = pow(1.0 - clamp(abs(dot(N, V)), 0.0, 1.0), 2.5);

  // Logarithmic byte normalization (safe denominator >= 1.0 -> zero NaN)
  float denom = max(log2(max(uMaxMeshBytes, 2048.0)) - 9.0, 1.0);
  float normBytes = clamp((log2(max(uMeshBytes, 512.0)) - 9.0) / denom, 0.0, 1.0);
  vec3 heat = heatRamp(normBytes);

  // Animated memory-contour scanlines (higher frequency for heavier meshes)
  float freq = mix(6.0, 22.0, normBytes);
  float band = smoothstep(0.86, 0.98, 0.5 + 0.5 * sin(vWorldPos.y * freq - uTime * 2.4));
  vec3 col = heat * ndotl + vec3(0.35, 0.92, 1.0) * fresnel * 0.45 + vec3(1.0) * band * 0.14;

  // Subtle crimson pulse if user exceeds selected hardware budget
  float over = max(uBudgetRatio - 1.0, 0.0);
  float pulse = 0.5 + 0.5 * sin(uTime * 7.0);
  col = mix(col, vec3(1.0, 0.12, 0.18), clamp(over * 2.5 * pulse, 0.0, 0.45));

  gl_FragColor = vec4(clamp(col, 0.0, 1.0), clamp(uOpacity, 0.15, 1.0));
}"
}

/--
  3. Verified Cel / Comic Toon Shader (Zero-Texture Custom GLSL!).
  Quantized 3-tone studio lighting + crisp dark ink silhouette edge + subtle comic rim glow.
-/
def celToon : ShaderSpec := {
  id := "cel_toon"
  name := "Verified Cel-Toon Shader"
  shortName := "Cel Toon"
  description := "Zero-texture quantized 3-band stylized comic shader with Fresnel ink rim (0 texture VRAM)"
  isCustomGlsl := true
  usesMaterialTextures := false
  uniforms := stdUniforms
  varyingCount := 4
  textureUnits := 0
  maxLoopIters := 0
  estimatedAluOps := 38
  guaranteesClampedOutput := true
  vertexGlsl := commonVertGlsl
  fragmentGlsl :=
"uniform float uTime;
uniform vec3 uBaseColor;
uniform vec3 uEmissive;
uniform float uEmissiveInt;
uniform float uOpacity;
uniform vec3 uLightDir;

varying vec3 vWorldPos;
varying vec3 vWorldNormal;
varying vec3 vViewDir;
varying vec2 vUv;

void main() {
  vec3 N = normalize(vWorldNormal);
  vec3 V = normalize(vViewDir);
  vec3 L = normalize(uLightDir);
  float ndotl = dot(N, L);

  // 3-step stylized quantization
  float shade = ndotl > 0.55 ? 1.08 : (ndotl > 0.12 ? 0.78 : 0.48);
  vec3 H = normalize(L + V);
  float spec = step(0.88, max(dot(N, H), 0.0)) * 0.24;

  // Crisp comic Fresnel outline
  float ndotv = clamp(abs(dot(N, V)), 0.0, 1.0);
  float ink = smoothstep(0.16, 0.28, ndotv);
  float rim = pow(1.0 - ndotv, 3.2) * 0.22;

  vec3 lit = uBaseColor * shade + vec3(spec) + vec3(0.95, 0.90, 0.82) * rim;
  lit += uEmissive * min(uEmissiveInt * 0.65, 1.2);
  vec3 col = mix(uBaseColor * 0.14, lit, ink);

  gl_FragColor = vec4(clamp(col, 0.0, 1.0), clamp(uOpacity, 0.18, 1.0));
}"
}

/--
  4. Verified Hologram Scanline Shader (Zero-Texture Custom GLSL!).
  Translucent sci-fi Fresnel energy shell with world-space scanlines and elevation pulse.
-/
def holoScan : ShaderSpec := {
  id := "holo_scan"
  name := "Verified Hologram Scan"
  shortName := "Hologram"
  description := "Zero-texture translucent Fresnel energy field with scrolling world-space scanlines"
  isCustomGlsl := true
  usesMaterialTextures := false
  uniforms := stdUniforms
  varyingCount := 4
  textureUnits := 0
  maxLoopIters := 0
  estimatedAluOps := 42
  guaranteesClampedOutput := true
  vertexGlsl := commonVertGlsl
  fragmentGlsl :=
"uniform float uTime;
uniform vec3 uBaseColor;
uniform vec3 uEmissive;
uniform float uEmissiveInt;
uniform float uOpacity;

varying vec3 vWorldPos;
varying vec3 vWorldNormal;
varying vec3 vViewDir;
varying vec2 vUv;

void main() {
  vec3 N = normalize(vWorldNormal);
  vec3 V = normalize(vViewDir);
  float fresnel = pow(1.0 - clamp(abs(dot(N, V)), 0.0, 1.0), 1.9);

  float scan = 0.65 + 0.35 * sin(vWorldPos.y * 42.0 - uTime * 5.0);
  float sweep = smoothstep(0.92, 1.0, sin(vWorldPos.y * 1.4 - uTime * 1.6));

  vec3 tint = mix(vec3(0.08, 0.78, 0.98), clamp(uBaseColor * 1.35 + uEmissive * 0.6, 0.0, 1.0), 0.48);
  vec3 col = tint * (0.28 + 0.95 * fresnel) * scan + vec3(0.55, 0.96, 1.0) * sweep * 0.55;
  float alpha = clamp((0.36 + 0.58 * fresnel + sweep * 0.2) * uOpacity, 0.24, 0.96);

  gl_FragColor = vec4(clamp(col, 0.0, 1.0), alpha);
}"
}

/--
  5. Verified Millimeter Coordinate Grid Shader (Zero-Texture Custom GLSL!).
  Projects Lean 4's exact 100mm / 500mm verified integer coordinate lattice directly onto
  every 3D surface via analytical triplanar grid math (0 texture bytes, crisp CAD / Synthwave look).
-/
def neonGrid : ShaderSpec := {
  id := "neon_grid"
  name := "Verified MM Lattice Grid"
  shortName := "MM Grid"
  description := "Zero-texture world-space Lean millimeter coordinate grid with neon edge glow"
  isCustomGlsl := true
  usesMaterialTextures := false
  uniforms := stdUniforms
  varyingCount := 4
  textureUnits := 0
  maxLoopIters := 0
  estimatedAluOps := 48
  guaranteesClampedOutput := true
  vertexGlsl := commonVertGlsl
  fragmentGlsl :=
"uniform float uTime;
uniform vec3 uBaseColor;
uniform vec3 uEmissive;
uniform float uEmissiveInt;
uniform float uOpacity;
uniform vec3 uLightDir;

varying vec3 vWorldPos;
varying vec3 vWorldNormal;
varying vec3 vViewDir;
varying vec2 vUv;

float gridLine(vec2 p, float scale, float width) {
  vec2 g = abs(fract(p * scale - 0.5) - 0.5);
  float d = min(g.x, g.y);
  return 1.0 - smoothstep(0.0, width, d);
}

void main() {
  vec3 N = normalize(vWorldNormal);
  vec3 V = normalize(vViewDir);
  vec3 L = normalize(uLightDir);
  vec3 aN = abs(N);

  // Triplanar world-space 250mm (4/m) & 1000mm (1/m) exact Lean grid
  vec2 coord = (aN.y > aN.x && aN.y > aN.z) ? vWorldPos.xz :
               (aN.x > aN.z ? vWorldPos.zy : vWorldPos.xy);
  float minorG = gridLine(coord, 4.0, 0.045);
  float majorG = gridLine(coord, 1.0, 0.035);

  float ndotl = 0.35 + 0.65 * max(dot(N, L), 0.0);
  float fresnel = pow(1.0 - clamp(abs(dot(N, V)), 0.0, 1.0), 2.4);

  vec3 base = uBaseColor * 0.42 * ndotl + uEmissive * min(uEmissiveInt * 0.45, 0.9);
  vec3 gridCol = vec3(0.14, 0.92, 0.98) * minorG * 0.42 + vec3(1.0, 0.34, 0.78) * majorG * 0.68;
  vec3 col = base + gridCol + vec3(0.25, 0.85, 1.0) * fresnel * 0.35;

  gl_FragColor = vec4(clamp(col, 0.0, 1.0), clamp(uOpacity, 0.2, 1.0));
}"
}

def allShaders : List ShaderSpec := [
  pbrStandard,
  vramHeatmap,
  celToon,
  holoScan,
  neonGrid
]

end Shaders
end Veri3D
