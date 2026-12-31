/-
  Veri3D.DSL
  Formally verifiable 3D Spatial GUI & Scene Description Language.
  Every geometric primitive and 3D GUI widget is strictly inscribed inside its
  exact millimeter AABB, and every animation carries an exact swept-volume envelope.
-/
import Veri3D.Core

namespace Veri3D

/-- 8-bit sRGB color (each channel verified in `[0, 255]`). -/
structure RGB where
  r : Nat
  g : Nat
  b : Nat
  deriving Repr, DecidableEq, BEq

def RGB.valid (c : RGB) : Prop := c.r ≤ 255 ∧ c.g ≤ 255 ∧ c.b ≤ 255
def RGB.checkValid (c : RGB) : Bool := decide (c.r ≤ 255) && decide (c.g ≤ 255) && decide (c.b ≤ 255)

/-- Procedural PBR material texture kinds rendered in Three.js. -/
inductive TextureKind where
  | solid
  | woodDark
  | woodWarm
  | woodFloor
  | marble
  | checkerTile
  | brass
  | leather
  | glass
  | neon
  | brushedMetal
  | stone
  | foliage
  | brick
  | fabric
  | hologram
  deriving Repr, DecidableEq, BEq

/-- Physically Based Rendering material (parameters in permille `[0, 1000]`). -/
structure Material where
  color             : RGB
  roughness         : Nat := 600   -- 0..1000
  metalness         : Nat := 100   -- 0..1000
  emissive          : RGB := ⟨0, 0, 0⟩
  emissiveIntensity : Nat := 0     -- 0..5000 (permille)
  opacity           : Nat := 1000  -- 100..1000 (permille)
  texture           : TextureKind := .solid
  deriving Repr, DecidableEq, BEq

def Material.valid (m : Material) : Prop :=
  m.color.valid ∧ m.emissive.valid ∧
  m.roughness ≤ 1000 ∧ m.metalness ≤ 1000 ∧
  m.emissiveIntensity ≤ 5000 ∧ 100 ≤ m.opacity ∧ m.opacity ≤ 1000

def Material.checkValid (m : Material) : Bool :=
  m.color.checkValid && m.emissive.checkValid &&
  decide (m.roughness ≤ 1000) && decide (m.metalness ≤ 1000) &&
  decide (m.emissiveIntensity ≤ 5000) && decide (100 ≤ m.opacity) && decide (m.opacity ≤ 1000)

/- Curated PBR Material Palette helpers. -/
namespace Mat
def solid (r g b : Nat) (rough : Nat := 650) (metal : Nat := 50) : Material :=
  { color := ⟨r, g, b⟩, roughness := rough, metalness := metal, texture := .solid }
def woodDark (r : Nat := 58) (g : Nat := 34) (b : Nat := 22) : Material :=
  { color := ⟨r, g, b⟩, roughness := 480, metalness := 40, texture := .woodDark }
def mahogany : Material :=
  { color := ⟨76, 36, 24⟩, roughness := 400, metalness := 60, texture := .woodDark }
def walnut : Material :=
  { color := ⟨98, 60, 36⟩, roughness := 520, metalness := 30, texture := .woodWarm }
def oakFloor : Material :=
  { color := ⟨110, 74, 46⟩, roughness := 550, metalness := 30, texture := .woodFloor }
def marbleWhite : Material :=
  { color := ⟨236, 232, 224⟩, roughness := 220, metalness := 80, texture := .marble }
def marbleDark : Material :=
  { color := ⟨54, 58, 66⟩, roughness := 200, metalness := 120, texture := .marble }
def brass : Material :=
  { color := ⟨214, 174, 78⟩, roughness := 240, metalness := 900, texture := .brass }
def chrome : Material :=
  { color := ⟨216, 224, 234⟩, roughness := 140, metalness := 950, texture := .brushedMetal }
def steel : Material :=
  { color := ⟨128, 138, 152⟩, roughness := 340, metalness := 820, texture := .brushedMetal }
def darkMetal : Material :=
  { color := ⟨42, 46, 54⟩, roughness := 420, metalness := 760, texture := .brushedMetal }
def leatherRed : Material :=
  { color := ⟨132, 28, 34⟩, roughness := 480, metalness := 40, texture := .leather }
def leatherBrown : Material :=
  { color := ⟨104, 56, 32⟩, roughness := 520, metalness := 40, texture := .leather }
def leatherBlack : Material :=
  { color := ⟨36, 36, 40⟩, roughness := 460, metalness := 60, texture := .leather }
def glass (r g b : Nat) (opacity : Nat := 420) : Material :=
  { color := ⟨r, g, b⟩, roughness := 80, metalness := 120, opacity := opacity, texture := .glass }
def liquid (r g b : Nat) (emissiveInt : Nat := 250) : Material :=
  { color := ⟨r, g, b⟩, roughness := 150, metalness := 50,
    emissive := ⟨r, g, b⟩, emissiveIntensity := emissiveInt, opacity := 850, texture := .glass }
def neon (r g b : Nat) (intensity : Nat := 2200) : Material :=
  { color := ⟨r, g, b⟩, roughness := 200, metalness := 0,
    emissive := ⟨r, g, b⟩, emissiveIntensity := intensity, texture := .neon }
def lampGlow (r : Nat := 255) (g : Nat := 224) (b : Nat := 164) (intensity : Nat := 2400) : Material :=
  { color := ⟨r, g, b⟩, roughness := 200, metalness := 0,
    emissive := ⟨r, g, b⟩, emissiveIntensity := intensity, texture := .neon }
def hologram (r g b : Nat) (intensity : Nat := 1800) : Material :=
  { color := ⟨r, g, b⟩, roughness := 150, metalness := 100,
    emissive := ⟨r, g, b⟩, emissiveIntensity := intensity, opacity := 680, texture := .hologram }
def stone (r : Nat := 188) (g : Nat := 182) (b : Nat := 170) : Material :=
  { color := ⟨r, g, b⟩, roughness := 820, metalness := 20, texture := .stone }
def foliage (r : Nat := 62) (g : Nat := 134) (b : Nat := 68) : Material :=
  { color := ⟨r, g, b⟩, roughness := 780, metalness := 0, texture := .foliage }
def fabric (r g b : Nat) : Material :=
  { color := ⟨r, g, b⟩, roughness := 850, metalness := 0, texture := .fabric }
def skin (r g b : Nat) : Material :=
  { color := ⟨r, g, b⟩, roughness := 620, metalness := 0, texture := .solid }
def water : Material :=
  { color := ⟨80, 195, 240⟩, roughness := 100, metalness := 100,
    emissive := ⟨30, 130, 180⟩, emissiveIntensity := 550, opacity := 780, texture := .glass }
end Mat

/-- Optional handheld prop carried smoothly at the tip of a verified Noodly Arm. -/
inductive NoodleProp where
  | none
  | cocktailShaker
  | cocktailGlass (liquidColor : RGB)
  | scannerPad    (glowColor : RGB)
  deriving Repr, DecidableEq, BEq

def NoodleProp.valid : NoodleProp → Prop
  | .none => True
  | .cocktailShaker => True
  | .cocktailGlass c => c.valid
  | .scannerPad c => c.valid

def NoodleProp.checkValid : NoodleProp → Bool
  | .none => true
  | .cocktailShaker => true
  | .cocktailGlass c => c.checkValid
  | .scannerPad c => c.checkValid

def NoodleProp.radiusMm : NoodleProp → Nat
  | .none => 0
  | .cocktailShaker => 36
  | .cocktailGlass _ => 38
  | .scannerPad _ => 38

def NoodleProp.topPadMm : NoodleProp → Nat
  | .none => 0
  | .cocktailShaker => 212
  | .cocktailGlass _ => 132
  | .scannerPad _ => 116

/--
  3D Geometric & Spatial GUI Primitives.
  Every primitive is strictly inscribed inside its owning `Element.box : AABB`.
-/
inductive Primitive where
  | box
  | roundedBox (bevelMm : Nat)
  | cylinder   (axis : Axis) (segments : Nat := 24)
  | sphere     (segments : Nat := 20)
  | cone       (axis : Axis) (inverted : Bool := false) (segments : Nat := 24)
  | torus      (axis : Axis) (tubeRatioPermille : Nat := 180)
  | capsule    (axis : Axis)
  /-- Flexible, undulating cartoon Noodly Arm proven strictly inside `Element.box` for all `t ∈ ℝ`! -/
  | noodleArm
      (shoulder handBase : Vec3)
      (ampX ampY ampZ : Nat)
      (tubeRadiusMm handRadiusMm : Nat)
      (freqMHz phaseMrad waveCyclesPermille : Nat)
      (skinColor : RGB)
      (prop : NoodleProp := .none)
  /-- Framed 3D Spatial GUI information panel with crisp title & text lines. -/
  | guiPanel   (title : String) (lines : List String) (accent : RGB) (bg : RGB) (facing : FaceDir)
  /-- Interactive 3D tactile pushbutton with verified inward press-travel. -/
  | guiButton  (label : String) (actionId : String) (accent : RGB) (facing : FaceDir) (pressTravelMm : Nat := 8)
  /-- Live 3D GUI progress/telemetry gauge inscribed inside its housing box. -/
  | guiGauge   (label : String) (valuePermille : Nat) (accent : RGB) (facing : FaceDir)
  /-- Glowing 3D illuminated typography sign (neon / holographic signage). -/
  | guiSign    (text : String) (subtext : String) (glowColor : RGB) (facing : FaceDir)
  deriving Repr, DecidableEq, BEq

def Primitive.valid (b : AABB) : Primitive → Prop
  | .box => True
  | .roundedBox bev =>
    2 * Int.ofNat bev < b.width ∧ 2 * Int.ofNat bev < b.height ∧ 2 * Int.ofNat bev < b.depth
  | .cylinder _ segs => 8 ≤ segs ∧ segs ≤ 64
  | .sphere segs => 8 ≤ segs ∧ segs ≤ 48
  | .cone _ _ segs => 8 ≤ segs ∧ segs ≤ 64
  | .torus _ ratio => 40 ≤ ratio ∧ ratio ≤ 450
  | .capsule _ => True
  | .noodleArm s h ax ay az rTube rHand freq _ _ skin prop =>
    8 ≤ rTube ∧ rTube ≤ rHand ∧ freq ≤ 20000 ∧ skin.valid ∧ prop.valid ∧
    b.contains (sweptNoodleAABB s h ax ay az rTube rHand prop.radiusMm prop.topPadMm)
  | .guiPanel _ _ acc bg _ => acc.valid ∧ bg.valid
  | .guiButton _ _ acc facing travel =>
    acc.valid ∧
    match facing with
    | .posX | .negX => Int.ofNat travel + 4 ≤ b.width
    | .posY | .negY => Int.ofNat travel + 4 ≤ b.height
    | .posZ | .negZ => Int.ofNat travel + 4 ≤ b.depth
  | .guiGauge _ val acc _ => acc.valid ∧ val ≤ 1000
  | .guiSign _ _ glow _ => glow.valid

def Primitive.checkValid (b : AABB) : Primitive → Bool
  | .box => true
  | .roundedBox bev =>
    decide (2 * Int.ofNat bev < b.width) &&
    decide (2 * Int.ofNat bev < b.height) &&
    decide (2 * Int.ofNat bev < b.depth)
  | .cylinder _ segs => decide (8 ≤ segs) && decide (segs ≤ 64)
  | .sphere segs => decide (8 ≤ segs) && decide (segs ≤ 48)
  | .cone _ _ segs => decide (8 ≤ segs) && decide (segs ≤ 64)
  | .torus _ ratio => decide (40 ≤ ratio) && decide (ratio ≤ 450)
  | .capsule _ => true
  | .noodleArm s h ax ay az rTube rHand freq _ _ skin prop =>
    decide (8 ≤ rTube) && decide (rTube ≤ rHand) && decide (freq ≤ 20000) &&
    skin.checkValid && prop.checkValid &&
    b.checkContains (sweptNoodleAABB s h ax ay az rTube rHand prop.radiusMm prop.topPadMm)
  | .guiPanel _ _ acc bg _ => acc.checkValid && bg.checkValid
  | .guiButton _ _ acc facing travel =>
    acc.checkValid &&
    match facing with
    | .posX | .negX => decide (Int.ofNat travel + 4 ≤ b.width)
    | .posY | .negY => decide (Int.ofNat travel + 4 ≤ b.height)
    | .posZ | .negZ => decide (Int.ofNat travel + 4 ≤ b.depth)
  | .guiGauge _ val acc _ => acc.checkValid && decide (val ≤ 1000)
  | .guiSign _ _ glow _ => glow.checkValid

/--
  Formally verified animation laws.
  Every animation has an exact, machine-verified swept bounding box enclosing
  100% of its motion for ALL time `t ∈ ℝ`.
-/
inductive Anim where
  | none
  /-- Sinusoidal bounded translation: `Δ(t) = (ax·sin(ωt+φ), ay·sin(...), az·sin(...))` -/
  | oscillate (ax ay az : Nat) (freqMHz : Nat) (phaseMrad : Nat := 0)
  /-- Base-anchored Y height pulse in `[minHeightMm, box.height]` (equalizers, water jets, gauges) -/
  | pulseY    (minHeightMm : Nat) (freqMHz : Nat) (phaseMrad : Nat := 0)
  /-- Continuous 360° spin around `pivot` and `axis` (fans, clock hands, orbiting planets) -/
  | spin      (axis : Axis) (pivot : Vec3) (speedMradPerSec : Int) (phaseMrad : Nat := 0)
  /-- Bounded-angle harmonic swing `θ(t) = α·sin(ωt+φ)` around `pivot` & `axis` (limbs, pendulums, heads) -/
  | swing     (axis : Axis) (pivot : Vec3) (bound : AngleBound) (freqMHz : Nat) (phaseMrad : Nat := 0)
  deriving Repr, DecidableEq, BEq

def Anim.valid (b : AABB) : Anim → Prop
  | .none => True
  | .oscillate _ _ _ freq _ => freq ≤ 20000
  | .pulseY minH freq _ => 2 ≤ minH ∧ Int.ofNat minH ≤ b.height ∧ freq ≤ 20000
  | .spin _ _ _ _ => True
  | .swing _ _ _ freq _ => freq ≤ 20000

def Anim.checkValid (b : AABB) : Anim → Bool
  | .none => true
  | .oscillate _ _ _ freq _ => decide (freq ≤ 20000)
  | .pulseY minH freq _ => decide (2 ≤ minH) && decide (Int.ofNat minH ≤ b.height) && decide (freq ≤ 20000)
  | .spin _ _ _ _ => true
  | .swing _ _ _ freq _ => decide (freq ≤ 20000)

/-- Compute the exact formally-verified swept AABB enclosing `b` across ALL `t ∈ ℝ`. -/
def Anim.sweptBox (b : AABB) : Anim → AABB
  | .none => b
  | .oscillate ax ay az _ _ => b.expand (Int.ofNat ax) (Int.ofNat ay) (Int.ofNat az)
  | .pulseY _ _ _ => b
  | .spin axis pivot _ _ => sweptSpinAABB b axis pivot
  | .swing axis pivot bound _ _ => sweptSwingAABB b axis pivot bound

/--
  Structural Support / Anti-Floating Specification.
  Prevents objects from accidentally floating in mid-air or sinking through floors.
-/
inductive SupportMode where
  /-- Flush on the room floor (`minY = room.minY`). -/
  | grounded
  /-- Flush on the room ceiling (`maxY = room.maxY`). -/
  | ceilingHung
  /-- Flush against an interior wall face. -/
  | wallMounted (wall : WallFace)
  /-- Rests flush atop a sibling element `parentId` with center inside its top footprint. -/
  | supportedBy (parentId : String)
  /-- Physically connected flush to a sibling element `parentId` (limbs, handles, fixtures). -/
  | attachedTo  (parentId : String)
  /-- Explicitly certified holographic / hovering 3D GUI or aerial drone. -/
  | floatingUI
  deriving Repr, DecidableEq, BEq

/-- Atomic 3D scene or GUI element. -/
structure Element where
  id       : String
  box      : AABB
  prim     : Primitive := .box
  mat      : Material
  anim     : Anim := .none
  support  : SupportMode := .grounded
  castShadow : Bool := true
  deriving Repr, DecidableEq, BEq

def Element.swept (e : Element) : AABB := e.anim.sweptBox e.box

/--
  Hierarchical Compositional Scene Tree.
  - `leaf`: single element
  - `kinematicGroup`: rigidly moving multi-part assembly (e.g. forearm+hand+shaker, 4-blade fan,
    ringed planet). Its `parts` are verified pairwise disjoint in local frame (hence for all `t`
    by rigid isometry), and `anim.sweptBox (union parts)` is strictly contained in `envelope`.
  - `zone`: spatial BVH node enclosing all children; compositional verification checks sibling
    envelopes at each level and implies GLOBAL flat pairwise disjointness of all leaf elements!
-/
inductive SceneNode where
  | leaf (elem : Element)
  | kinematicGroup
      (id : String)
      (envelope : AABB)
      (anim : Anim)
      (support : SupportMode)
      (parts : List Element)
  | zone
      (id : String)
      (envelope : AABB)
      (children : List SceneNode)
  deriving Repr

def SceneNode.id : SceneNode → String
  | .leaf e => e.id
  | .kinematicGroup id _ _ _ _ => id
  | .zone id _ _ => id

def SceneNode.envelope : SceneNode → AABB
  | .leaf e => e.swept
  | .kinematicGroup _ env _ _ _ => env
  | .zone _ env _ => env

/-- Base static bounding box of a node (used for flush support checks between siblings). -/
def SceneNode.baseBox : SceneNode → AABB
  | .leaf e => e.box
  | .kinematicGroup _ _ _ _ parts => AABB.unionList (parts.map (·.box))
  | .zone _ env _ => env

/-- Auto-wrapping smart constructor for a verified spatial zone (tight bounding envelope). -/
def mkZone (id : String) (children : List SceneNode) : SceneNode :=
  .zone id (AABB.unionList (children.map SceneNode.envelope)) children

/-- Auto-wrapping smart constructor for a rigidly animated multi-part kinematic group. -/
def mkKinematic (id : String) (anim : Anim) (support : SupportMode) (parts : List Element) : SceneNode :=
  let baseUnion := AABB.unionList (parts.map (·.box))
  .kinematicGroup id (anim.sweptBox baseUnion) anim support parts

/-- Room shell enclosing the scene (rendered as exterior interior-facing walls, floor, ceiling). -/
structure Room where
  interior      : AABB
  floorMat      : Material
  wallMat       : Material
  ceilingMat    : Material
  skyColor      : RGB := ⟨12, 14, 22⟩
  fogColor      : RGB := ⟨12, 14, 22⟩
  fogDensity    : Nat := 12       -- permille * 1e-3 (e.g. 12 => 0.012)
  openSky       : Bool := false   -- true for outdoor courtyards (no solid roof/walls rendered)
  deriving Repr

/-- Light source (point, spot, or directional). -/
inductive LightKind where
  | point (distanceMm : Nat)
  | spot  (target : Vec3) (angleDeg : Nat) (distanceMm : Nat)
  | directional (target : Vec3)
  deriving Repr

structure Light where
  id        : String
  kind      : LightKind
  pos       : Vec3
  color     : RGB
  intensity : Nat  -- permille (e.g. 2000 = 2.0)
  castShadow : Bool := false
  deriving Repr

/-- Verified camera preset (strictly inside room, clear of ALL swept envelopes, safe near/far). -/
structure CameraPreset where
  id          : String
  name        : String
  pos         : Vec3
  target      : Vec3
  fovDeg      : Nat := 50
  nearMm      : Int := 100
  farMm       : Int := 50000
  clearanceMm : Int := 150
  deriving Repr

/-- Complete 3D Scene specification. -/
structure Scene where
  id          : String
  title       : String
  subtitle    : String
  room        : Room
  ambientColor : RGB := ⟨180, 170, 165⟩
  ambientIntensity : Nat := 450
  lights      : List Light
  cameras     : List CameraPreset
  root        : SceneNode
  deriving Repr

/-! ### Ergonomic Spatial Layout Combinators -/

/-- Place an element flush on top of a base AABB, offset by `(dx, dz)` from base center. -/
def stackOnBox (id : String) (baseId : String) (base : AABB)
    (w h d : Int) (dx dz : Int) (prim : Primitive) (mat : Material)
    (anim : Anim := .none) : Element :=
  let cx := (base.minX + base.maxX) / 2 + dx
  let cz := (base.minZ + base.maxZ) / 2 + dz
  { id := id
    box := AABB.mkBox (cx - w / 2) base.maxY (cz - d / 2) w h d
    prim := prim
    mat := mat
    anim := anim
    support := .supportedBy baseId }

/-- Mount a 3D GUI widget or fixture flush on the North (`minZ`) wall facing `+Z`. -/
def mountNorthWall (id : String) (room : AABB) (x y w h thickness : Int)
    (prim : Primitive) (mat : Material) (anim : Anim := .none) : Element :=
  { id := id
    box := AABB.mkBox x y room.minZ w h thickness
    prim := prim
    mat := mat
    anim := anim
    support := .wallMounted .north }

/-- Mount a 3D GUI widget or fixture flush on the West (`minX`) wall facing `+X`. -/
def mountWestWall (id : String) (room : AABB) (y z thickness h d : Int)
    (prim : Primitive) (mat : Material) (anim : Anim := .none) : Element :=
  { id := id
    box := AABB.mkBox room.minX y z thickness h d
    prim := prim
    mat := mat
    anim := anim
    support := .wallMounted .west }

/-- Mount a 3D GUI widget or fixture flush on the East (`maxX`) wall facing `-X`. -/
def mountEastWall (id : String) (room : AABB) (y z thickness h d : Int)
    (prim : Primitive) (mat : Material) (anim : Anim := .none) : Element :=
  { id := id
    box := AABB.mkBox (room.maxX - thickness) y z thickness h d
    prim := prim
    mat := mat
    anim := anim
    support := .wallMounted .east }

/-- Build a horizontal X-axis row of evenly-spaced items with guaranteed gap `gapMm`. -/
def layoutRowX {α : Type} (startX strideX : Int) (items : List α)
    (mk : Nat → Int → α → SceneNode) : List SceneNode :=
  let rec go (idx : Nat) (x : Int) : List α → List SceneNode
    | [] => []
    | a :: as => mk idx x a :: go (idx + 1) (x + strideX) as
  go 0 startX items

/-- Build a 2D Grid of 3D GUI buttons facing `+Z` on a front panel plane `zFront`. -/
def guiButtonGridZ (prefixId panelId : String) (startX topY zFront : Int)
    (btnW btnH btnD gapX gapY : Int) (cols : Nat)
    (specs : List (String × String × RGB)) : List SceneNode :=
  let rec go (idx : Nat) : List (String × String × RGB) → List SceneNode
    | [] => []
    | (label, actionId, accent) :: rest =>
      let col := idx % cols
      let row := idx / cols
      let bx := startX + Int.ofNat col * (btnW + gapX)
      let by_ := topY - Int.ofNat row * (btnH + gapY) - btnH
      let elem : Element := {
        id := s!"{prefixId}_btn_{idx}"
        box := AABB.mkBox bx by_ zFront btnW btnH btnD
        prim := .guiButton label actionId accent .posZ (min 8 (btnD.toNat / 2))
        mat := { color := accent, roughness := 300, metalness := 250,
                 emissive := accent, emissiveIntensity := 450 }
        support := .attachedTo panelId
      }
      .leaf elem :: go (idx + 1) rest
  go 0 specs

end Veri3D
