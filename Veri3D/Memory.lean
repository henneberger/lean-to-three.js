/-
  Veri3D.Memory
  Formally Verified GPU / VRAM Memory Accounting & Hardware Tier Limits.

  Computes exact conservative upper bounds on WebGL2 GPU memory allocations:
    1. Vertex + Index Buffer Geometry Bytes (parameterized by `MeshLOD`)
    2. Procedural Material Texture Bytes (RGBA8 + mipmap geometric series 4/3; 0 B for pure GLSL shaders!)
    3. 3D GUI Canvas Texture Bytes (RGBA8 + mipmaps)
    4. Shadow Map Render Target Bytes (exact 6× cubemap factor for PointLights vs 1× for Dir/Spot!)
    5. WebGL Framebuffer / MSAA Backing Store Bytes
    6. Shader std140 Uniform Buffer Bytes

  Provides `checkMemoryBudgetValid_sound` proving:
    - Total VRAM bytes ≤ `profile.maxVramBytes`
    - Total triangles  ≤ `profile.maxTriangles`
    - Total draw calls ≤ `profile.maxDrawCalls`
    - Active shader satisfies `ShaderSpec.valid profile.shaderLimits`
-/
import Veri3D.Core
import Veri3D.DSL
import Veri3D.Shaders

namespace Veri3D

/-- Geometry tessellation level of detail (enforced identically in Lean & Three.js). -/
inductive MeshLOD where
  | low
  | medium
  | high
  deriving Repr, DecidableEq, BEq

namespace MeshLOD

def label : MeshLOD → String
  | .low    => "low"
  | .medium => "medium"
  | .high   => "high"

def segCap : MeshLOD → Nat
  | .low    => 14
  | .medium => 24
  | .high   => 36

def roundedBoxCurveSegs : MeshLOD → Nat
  | .low    => 3
  | .medium => 4
  | .high   => 6

def roundedBoxBevelSegs : MeshLOD → Nat
  | .low    => 1
  | .medium => 2
  | .high   => 2

def roundedBoxVerts : MeshLOD → Nat
  | .low    => 384   -- Three.js exact cs=3, bs=1: 372 verts
  | .medium => 720   -- Three.js exact cs=4, bs=2: 708 verts
  | .high   => 1024  -- Three.js exact cs=6, bs=2: 996 verts

def noodleSegs : MeshLOD → Nat
  | .low    => 12
  | .medium => 24
  | .high   => 36

def noodleRad : MeshLOD → Nat
  | .low    => 8
  | .medium => 12
  | .high   => 16

def torusRadial : MeshLOD → Nat
  | .low    => 10
  | .medium => 14
  | .high   => 18

def torusTubular : MeshLOD → Nat
  | .low    => 24
  | .medium => 36
  | .high   => 48

def capsuleCap : MeshLOD → Nat
  | .low    => 4
  | .medium => 6
  | .high   => 8

def capsuleRadial : MeshLOD → Nat
  | .low    => 10
  | .medium => 16
  | .high   => 24

end MeshLOD

/-- Hardware GPU Memory Limit & Rendering Profile. -/
structure RenderProfile where
  id                : String
  name              : String
  shortName         : String
  maxVramBytes      : Nat
  maxTriangles      : Nat
  maxDrawCalls      : Nat
  lod               : MeshLOD
  matTexRes         : Nat   -- 0, 256, or 512 px square procedural material textures
  guiTexRes         : Nat   -- 192, 256, or 512 px base width for 3D GUI canvas textures
  shadowRes         : Nat   -- 0 (off), 512, or 1024 px shadow map resolution
  fbWidth           : Nat   -- Framebuffer logical width (px)
  fbHeight          : Nat   -- Framebuffer logical height (px)
  fbMsaaSamples     : Nat   -- 1 (no MSAA), 2, or 4
  shaderLimits      : ShaderLimits
  deriving Repr, DecidableEq, BEq

/-! ### Exact Conservative GPU Memory Calculators -/

/-- Exact RGBA8 texture bytes including full mipmap chain (`4/3 * 4 * w * h`, rounded up). -/
def rgba8MipBytes (w h : Nat) : Nat :=
  if w = 0 || h = 0 then 0
  else (w * h * 16 + 2) / 3

/-- Vertex & index counts for an upright prop carried by a `noodleArm`. -/
def noodlePropVerts (lod : MeshLOD) : NoodleProp → Nat
  | .none => 0
  | .cocktailShaker =>
    let s := min 20 lod.segCap
    (s + 1) * 4 + 2 + (s + 1) * 3 + 1 + (min 16 lod.segCap + 1) * 4 + 2
  | .cocktailGlass _ =>
    let s1 := min 14 lod.segCap
    let s2 := min 20 lod.segCap
    let s3 := min 12 lod.segCap
    (s1 + 1) * 4 + 2 + (s2 + 1) * 3 + 1 + (s3 + 1) * 11
  | .scannerPad _ => 48

def noodlePropIndices (lod : MeshLOD) : NoodleProp → Nat
  | .none => 0
  | .cocktailShaker =>
    let s := min 20 lod.segCap
    s * 12 + s * 6 + min 16 lod.segCap * 12
  | .cocktailGlass _ =>
    let s1 := min 14 lod.segCap
    let s2 := min 20 lod.segCap
    let s3 := min 12 lod.segCap
    s1 * 12 + s2 * 6 + s3 * 10 * 6
  | .scannerPad _ => 72

/-- Conservative upper bound on vertex count for a single `Primitive` at `lod`. -/
def primVertCount (lod : MeshLOD) : Primitive → Nat
  | .box => 24
  | .roundedBox _ => lod.roundedBoxVerts
  | .cylinder _ segs =>
    let s := min segs lod.segCap
    (s + 1) * 4 + 2
  | .sphere segs =>
    let s := min segs lod.segCap
    let rings := max 10 ((s * 3 + 2) / 4)
    (s + 1) * (rings + 1)
  | .cone _ _ segs =>
    let s := min segs lod.segCap
    (s + 1) * 3 + 1
  | .torus _ _ =>
    (lod.torusRadial + 1) * (lod.torusTubular + 1)
  | .capsule _ =>
    match lod with
    | .low    => 208  -- Three.js exact CapsuleGeometry(4,10): 198 verts
    | .medium => 456  -- Three.js exact CapsuleGeometry(6,16): 442 verts
    | .high   => 864  -- Three.js exact CapsuleGeometry(8,24): 850 verts
  | .noodleArm _ _ _ _ _ _ _ _ _ _ _ prop =>
    let tubeV := (lod.noodleSegs + 1) * (lod.noodleRad + 1)
    let capS := min 16 lod.segCap
    let shSphereV := (capS + 1) * 15
    let hdSphereV := (capS + 1) * 15
    tubeV + shSphereV + hdSphereV + noodlePropVerts lod prop
  | .guiPanel .. => 28
  | .guiSign ..  => 28
  | .guiGauge .. => 28
  | .guiButton .. => 52

/-- Conservative upper bound on index count (`triangles = indexCount / 3`) for a `Primitive`. -/
def primIndexCount (lod : MeshLOD) : Primitive → Nat
  | .box => 36
  | .roundedBox _ => lod.roundedBoxVerts -- non-indexed ExtrudeGeometry: index == vert count
  | .cylinder _ segs =>
    let s := min segs lod.segCap
    s * 12
  | .sphere segs =>
    let s := min segs lod.segCap
    let rings := max 10 ((s * 3 + 2) / 4)
    s * rings * 6
  | .cone _ _ segs =>
    let s := min segs lod.segCap
    s * 6
  | .torus _ _ =>
    lod.torusRadial * lod.torusTubular * 6
  | .capsule _ =>
    match lod with
    | .low    => 1044 -- Three.js exact CapsuleGeometry(4,10): 1020 indices
    | .medium => 2448 -- Three.js exact CapsuleGeometry(6,16): 2400 indices
    | .high   => 4800 -- Three.js exact CapsuleGeometry(8,24): 4752 indices
  | .noodleArm _ _ _ _ _ _ _ _ _ _ _ prop =>
    let tubeI := lod.noodleSegs * lod.noodleRad * 6
    let capS := min 16 lod.segCap
    let shSphereI := capS * 14 * 6
    let hdSphereI := capS * 14 * 6
    tubeI + shSphereI + hdSphereI + noodlePropIndices lod prop
  | .guiPanel .. => 42
  | .guiSign ..  => 42
  | .guiGauge .. => 42
  | .guiButton .. => 78

/-- Geometry buffer bytes for one primitive: `32 B/vert (pos+norm+uv) + 4 B/idx (Uint32)`. -/
def primGeomBytes (lod : MeshLOD) (p : Primitive) : Nat :=
  primVertCount lod p * 32 + primIndexCount lod p * 4

/-- Draw call count for one primitive (e.g. guiPanel = housing + screen = 2, noodleArm = tube+sh+hand+prop). -/
def primDrawCalls : Primitive → Nat
  | .guiPanel .. | .guiSign .. | .guiGauge .. => 2
  | .guiButton .. => 3
  | .noodleArm _ _ _ _ _ _ _ _ _ _ _ prop =>
    match prop with
    | .none => 3
    | .cocktailShaker => 6
    | .cocktailGlass _ => 6
    | .scannerPad _ => 5
  | _ => 1

/-- Canvas texture bytes allocated by a 3D GUI widget at base resolution `guiTexRes`. -/
def primGuiTexBytes (guiTexRes : Nat) : Primitive → Nat
  | .guiPanel .. => rgba8MipBytes guiTexRes ((guiTexRes * 3) / 4)
  | .guiSign ..  => rgba8MipBytes ((guiTexRes * 3) / 2) (guiTexRes / 2)
  | .guiGauge .. => rgba8MipBytes (guiTexRes / 2) guiTexRes
  | .guiButton .. =>
    -- Idle + pressed state textures (2 small button textures)
    2 * rgba8MipBytes (guiTexRes / 2) (guiTexRes / 4)
  | _ => 0

/-- Total proven GPU bytes for a single element (geometry + any owned GUI canvas textures). -/
def elementGpuBytes (lod : MeshLOD) (guiTexRes : Nat) (e : Element) : Nat :=
  primGeomBytes lod e.prim + primGuiTexBytes guiTexRes e.prim

/-! ### Recursive Scene-Tree Resource Summations -/

mutual
def nodeGeomBytes (lod : MeshLOD) : SceneNode → Nat
  | .leaf e => primGeomBytes lod e.prim
  | .kinematicGroup _ _ _ _ parts => parts.foldl (fun acc p => acc + primGeomBytes lod p.prim) 0
  | .zone _ _ children => nodeListGeomBytes lod children

def nodeListGeomBytes (lod : MeshLOD) : List SceneNode → Nat
  | [] => 0
  | c :: cs => nodeGeomBytes lod c + nodeListGeomBytes lod cs
end

mutual
def nodeIndexCount (lod : MeshLOD) : SceneNode → Nat
  | .leaf e => primIndexCount lod e.prim
  | .kinematicGroup _ _ _ _ parts => parts.foldl (fun acc p => acc + primIndexCount lod p.prim) 0
  | .zone _ _ children => nodeListIndexCount lod children

def nodeListIndexCount (lod : MeshLOD) : List SceneNode → Nat
  | [] => 0
  | c :: cs => nodeIndexCount lod c + nodeListIndexCount lod cs
end

mutual
def nodeDrawCalls : SceneNode → Nat
  | .leaf e => primDrawCalls e.prim
  | .kinematicGroup _ _ _ _ parts => parts.foldl (fun acc p => acc + primDrawCalls p.prim) 0
  | .zone _ _ children => nodeListDrawCalls children

def nodeListDrawCalls : List SceneNode → Nat
  | [] => 0
  | c :: cs => nodeDrawCalls c + nodeListDrawCalls cs
end

mutual
def nodeGuiTexBytes (guiTexRes : Nat) : SceneNode → Nat
  | .leaf e => primGuiTexBytes guiTexRes e.prim
  | .kinematicGroup _ _ _ _ parts => parts.foldl (fun acc p => acc + primGuiTexBytes guiTexRes p.prim) 0
  | .zone _ _ children => nodeListGuiTexBytes guiTexRes children

def nodeListGuiTexBytes (guiTexRes : Nat) : List SceneNode → Nat
  | [] => 0
  | c :: cs => nodeGuiTexBytes guiTexRes c + nodeListGuiTexBytes guiTexRes cs
end

/-- Distinct procedural material textures cached once per `TextureKind` (max 11 procedural kinds). -/
def isProceduralTex : TextureKind → Bool
  | .solid | .neon | .glass => false
  | _ => true

def insertUniqueTex (k : TextureKind) (ks : List TextureKind) : List TextureKind :=
  if isProceduralTex k && !(ks.elem k) then k :: ks else ks

mutual
def collectNodeTexKinds : SceneNode → List TextureKind → List TextureKind
  | .leaf e, acc => insertUniqueTex e.mat.texture acc
  | .kinematicGroup _ _ _ _ parts, acc =>
    parts.foldl (fun a p => insertUniqueTex p.mat.texture a) acc
  | .zone _ _ children, acc => collectListTexKinds children acc

def collectListTexKinds : List SceneNode → List TextureKind → List TextureKind
  | [], acc => acc
  | c :: cs, acc => collectListTexKinds cs (collectNodeTexKinds c acc)
end

def sceneDistinctTexCount (s : Scene) : Nat :=
  let base := insertUniqueTex s.room.floorMat.texture
              (insertUniqueTex s.room.wallMat.texture
              (insertUniqueTex s.room.ceilingMat.texture []))
  (collectNodeTexKinds s.root base).length

/-- Room shell geometry bytes (floor + 4 walls + ceiling or 4 curbs = at most 6 boxes). -/
def roomShellGeomBytes : Nat := 6 * primGeomBytes .low .box
def roomShellTriangles : Nat := 6 * 12
def roomShellDrawCalls : Nat := 6

/-- Material procedural texture bytes (0 bytes when using a zero-texture verified GLSL shader!). -/
def sceneMatTexBytes (s : Scene) (prof : RenderProfile) (sh : ShaderSpec) : Nat :=
  if sh.usesMaterialTextures then
    sceneDistinctTexCount s * rgba8MipBytes prof.matTexRes prof.matTexRes
  else 0

/-- Shadow map GPU render-target bytes (exact 6× cubemap faces for PointLights!). -/
def lightShadowBytes (shadowRes : Nat) (l : Light) : Nat :=
  if !l.castShadow || shadowRes = 0 then 0
  else match l.kind with
    | .point _       => 6 * shadowRes * shadowRes * 4
    | .spot ..       => shadowRes * shadowRes * 4
    | .directional _ => shadowRes * shadowRes * 4

def sceneShadowBytes (s : Scene) (prof : RenderProfile) : Nat :=
  s.lights.foldl (fun acc l => acc + lightShadowBytes prof.shadowRes l) 0

/-- Framebuffer + MSAA color (4 B) + depth/stencil (4 B) backing store bytes. -/
def profileFramebufferBytes (prof : RenderProfile) : Nat :=
  prof.fbWidth * prof.fbHeight * 8 * prof.fbMsaaSamples

/-- Total geometry bytes across room shell + scene tree. -/
def sceneGeomBytes (s : Scene) (lod : MeshLOD) : Nat :=
  roomShellGeomBytes + nodeGeomBytes lod s.root

/-- Total triangles across room shell + scene tree. -/
def sceneTriangleCount (s : Scene) (lod : MeshLOD) : Nat :=
  roomShellTriangles + (nodeIndexCount lod s.root + 2) / 3

/-- Total draw calls across room shell + scene tree. -/
def sceneDrawCallCount (s : Scene) : Nat :=
  roomShellDrawCalls + nodeDrawCalls s.root

/-- Total GUI canvas texture bytes across scene tree. -/
def sceneGuiTexBytes (s : Scene) (prof : RenderProfile) : Nat :=
  nodeGuiTexBytes prof.guiTexRes s.root

/-- Total shader uniform buffer bytes across all draw calls. -/
def sceneUniformBytes (s : Scene) (sh : ShaderSpec) : Nat :=
  sceneDrawCallCount s * sh.uniformBytes

/--
  TOTAL FORMALLY ACCOUNTED GPU VRAM BYTES for `(scene, profile, shader)`.
-/
def sceneTotalVramBytes (s : Scene) (prof : RenderProfile) (sh : ShaderSpec) : Nat :=
  sceneGeomBytes s prof.lod +
  sceneMatTexBytes s prof sh +
  sceneGuiTexBytes s prof +
  sceneShadowBytes s prof +
  profileFramebufferBytes prof +
  sceneUniformBytes s sh

/-! ### Formal Memory-Limit Verification Predicate & Monotonicity Theorems -/

/--
  FORMAL GPU MEMORY & SHADER SAFETY SPECIFICATION (`MemoryBudgetValid`):
  Guarantees that rendering `s` with hardware tier `prof` and shader `sh`:
    1. Strictly respects the hard GPU VRAM ceiling (`sceneTotalVramBytes ≤ prof.maxVramBytes`)
    2. Strictly respects triangle & draw-call ceilings
    3. Strictly satisfies shader loop-termination, ALU, uniform, varying, and texture-unit limits!
-/
def MemoryBudgetValid (s : Scene) (prof : RenderProfile) (sh : ShaderSpec) : Prop :=
  sceneTotalVramBytes s prof sh ≤ prof.maxVramBytes ∧
  sceneTriangleCount s prof.lod ≤ prof.maxTriangles ∧
  sceneDrawCallCount s ≤ prof.maxDrawCalls ∧
  sh.valid prof.shaderLimits

def checkMemoryBudgetValid (s : Scene) (prof : RenderProfile) (sh : ShaderSpec) : Bool :=
  decide (sceneTotalVramBytes s prof sh ≤ prof.maxVramBytes) &&
  decide (sceneTriangleCount s prof.lod ≤ prof.maxTriangles) &&
  decide (sceneDrawCallCount s ≤ prof.maxDrawCalls) &&
  sh.checkValid prof.shaderLimits

theorem checkMemoryBudgetValid_sound {s : Scene} {prof : RenderProfile} {sh : ShaderSpec}
    (h : checkMemoryBudgetValid s prof sh = true) : MemoryBudgetValid s prof sh := by
  unfold checkMemoryBudgetValid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, ShaderSpec.checkValid_sound h.2⟩

/--
  Zero-Texture Shader VRAM Reduction Theorem:
  Switching to a zero-texture verified GLSL shader with equal/smaller uniform footprint
  monotonically reduces or preserves total scene VRAM!
-/
theorem zero_tex_shader_reduces_vram (s : Scene) (prof : RenderProfile) (shZero shTex : ShaderSpec)
    (hZero : shZero.usesMaterialTextures = false)
    (hUnif : shZero.uniformBytes ≤ shTex.uniformBytes) :
    sceneTotalVramBytes s prof shZero ≤ sceneTotalVramBytes s prof shTex := by
  unfold sceneTotalVramBytes sceneMatTexBytes sceneUniformBytes
  rw [hZero]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 : sceneDrawCallCount s * shZero.uniformBytes ≤ sceneDrawCallCount s * shTex.uniformBytes :=
    Nat.mul_le_mul_left _ hUnif
  omega

/--
  Shadows-Off VRAM Reduction Theorem:
  Disabling shadow maps (`shadowRes = 0`) eliminates 100% of shadow render-target VRAM!
-/
theorem shadows_off_zero_bytes (s : Scene) (prof : RenderProfile) (h : prof.shadowRes = 0) :
    sceneShadowBytes s prof = 0 := by
  unfold sceneShadowBytes
  rw [h]
  suffices ∀ (ls : List Light) (acc : Nat), acc = 0 →
      ls.foldl (fun a l => a + lightShadowBytes 0 l) acc = 0
    from this s.lights 0 rfl
  intro ls
  induction ls with
  | nil => intro acc hacc; exact hacc
  | cons l rest ih =>
    intro acc hacc
    simp only [List.foldl]
    apply ih
    unfold lightShadowBytes
    simp [hacc]

/-! ### Curated Formally-Verified Hardware Memory Limit Profiles -/

namespace Profiles

private def strictShaderLimits : ShaderLimits := {
  maxLoopIters    := 8
  maxAluOps       := 128
  maxUniformBytes := 256
  maxVaryings     := 8
  maxTextureUnits := 4
}

/-- Tier 1: Ultra-Lean 16 MB Embedded / Zero-Shadow Profile (16,777,216 bytes hard cap). -/
def ultraLean16MB : RenderProfile := {
  id := "ultra_lean_16mb"
  name := "Ultra-Lean 16 MB (Embedded)"
  shortName := "16 MB Lean"
  maxVramBytes := 16 * 1024 * 1024
  maxTriangles := 45000
  maxDrawCalls := 400
  lod := .low
  matTexRes := 256
  guiTexRes := 192
  shadowRes := 0
  fbWidth := 960
  fbHeight := 540
  fbMsaaSamples := 1
  shaderLimits := strictShaderLimits
}

/-- Tier 2: Mobile WebGL 48 MB Profile (50,331,648 bytes hard cap). -/
def mobile48MB : RenderProfile := {
  id := "mobile_48mb"
  name := "Mobile WebGL 48 MB"
  shortName := "48 MB Mobile"
  maxVramBytes := 48 * 1024 * 1024
  maxTriangles := 120000
  maxDrawCalls := 400
  lod := .medium
  matTexRes := 256
  guiTexRes := 256
  shadowRes := 512
  fbWidth := 1280
  fbHeight := 720
  fbMsaaSamples := 2
  shaderLimits := strictShaderLimits
}

/-- Tier 3: Desktop Standard 128 MB Profile (134,217,728 bytes hard cap). -/
def desktop128MB : RenderProfile := {
  id := "desktop_128mb"
  name := "Desktop Standard 128 MB"
  shortName := "128 MB Desktop"
  maxVramBytes := 128 * 1024 * 1024
  maxTriangles := 180000
  maxDrawCalls := 400
  lod := .medium
  matTexRes := 512
  guiTexRes := 512
  shadowRes := 1024
  fbWidth := 1440
  fbHeight := 900
  fbMsaaSamples := 4
  shaderLimits := strictShaderLimits
}

/-- Tier 4: Workstation Ultra 256 MB Profile (268,435,456 bytes hard cap). -/
def workstation256MB : RenderProfile := {
  id := "workstation_256mb"
  name := "Workstation Ultra 256 MB"
  shortName := "256 MB Ultra"
  maxVramBytes := 256 * 1024 * 1024
  maxTriangles := 320000
  maxDrawCalls := 400
  lod := .high
  matTexRes := 512
  guiTexRes := 512
  shadowRes := 1024
  fbWidth := 1920
  fbHeight := 1080
  fbMsaaSamples := 4
  shaderLimits := strictShaderLimits
}

def allProfiles : List RenderProfile := [
  ultraLean16MB,
  mobile48MB,
  desktop128MB,
  workstation256MB
]

end Profiles

/-- Verify a scene against EVERY `(profile, shader)` pair in our full certification matrix! -/
def AllProfilesShadersValid (s : Scene) : Prop :=
  ∀ prof ∈ Profiles.allProfiles, ∀ sh ∈ Shaders.allShaders, MemoryBudgetValid s prof sh

def checkAllProfilesShadersValid (s : Scene) : Bool :=
  Profiles.allProfiles.all fun prof =>
    Shaders.allShaders.all fun sh =>
      checkMemoryBudgetValid s prof sh

theorem checkAllProfilesShadersValid_sound (s : Scene)
    (h : checkAllProfilesShadersValid s = true) : AllProfilesShadersValid s := by
  unfold checkAllProfilesShadersValid at h
  intro prof hprof sh hsh
  have h1 := List.all_eq_true.mp h prof hprof
  have h2 := List.all_eq_true.mp h1 sh hsh
  exact checkMemoryBudgetValid_sound h2

end Veri3D
