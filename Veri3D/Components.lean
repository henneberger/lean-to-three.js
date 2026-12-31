/-
  Veri3D.Components
  Reusable, architecturally proportioned, collision-free 3D component builders
  (animated articulated characters, bar stools, glassware, bottles, pendant lamps,
  spinning ceiling fans, trees, and 3D GUI widgets).
-/
import Veri3D.Core
import Veri3D.DSL

namespace Veri3D.Components

open Veri3D

/-- Character appearance palette. -/
structure CharStyle where
  skin   : Material
  hair   : Material
  shirt  : Material
  pants  : Material
  shoes  : Material
  accent : Material -- bowtie / apron / scarf / uniform stripe
  deriving Repr

/-- Optional handheld prop held by a character's right arm. -/
inductive HeldProp where
  | none
  | cocktailShaker
  | cocktailGlass (liquidColor : RGB)
  | scannerPad (glowColor : RGB)
  deriving Repr

/-- Build an articulated head + hair + eyes + nose rigid kinematic group turning smoothly on Y. -/
def mkHeadGroup (id neckId : String) (cx y0 cz : Int) (facingPosZ : Bool)
    (style : CharStyle) (freqMHz phaseMrad : Nat) (bound : AngleBound := .deg20) : SceneNode :=
  let eyeZ0 := if facingPosZ then cz + 92 else cz - 104
  let noseZ0 := if facingPosZ then cz + 92 else cz - 110
  let headParts : List Element := [
    -- Cranium (y0 .. y0+196)
    { id := "skull", box := AABB.mkBox (cx - 88) y0 (cz - 92) 176 196 184
      prim := .roundedBox 36, mat := style.skin, support := .floatingUI },
    -- Hair crown sitting flush on top of skull (y0+196 .. y0+242)
    { id := "hair_top", box := AABB.mkBox (cx - 94) (y0 + 196) (cz - 98) 188 46 196
      prim := .roundedBox 18, mat := style.hair, support := .floatingUI },
    -- Hair back (strictly behind skull)
    { id := "hair_back",
      box := if facingPosZ
             then AABB.mkBox (cx - 92) (y0 + 50) (cz - 112) 184 146 20
             else AABB.mkBox (cx - 92) (y0 + 50) (cz + 92) 184 146 20
      prim := .roundedBox 6, mat := style.hair, support := .floatingUI },
    -- Eyes flush on front face of skull
    { id := "eye_l", box := AABB.mkBox (cx - 46) (y0 + 114) eyeZ0 22 22 12
      prim := .sphere 12, mat := Mat.solid 22 24 30 200 100, support := .floatingUI },
    { id := "eye_r", box := AABB.mkBox (cx + 24) (y0 + 114) eyeZ0 22 22 12
      prim := .sphere 12, mat := Mat.solid 22 24 30 200 100, support := .floatingUI },
    -- Expressive eyebrows above eyes
    { id := "brow_l", box := AABB.mkBox (cx - 52) (y0 + 142) eyeZ0 34 10 10
      prim := .roundedBox 3, mat := style.hair, support := .floatingUI },
    { id := "brow_r", box := AABB.mkBox (cx + 18) (y0 + 142) eyeZ0 34 10 10
      prim := .roundedBox 3, mat := style.hair, support := .floatingUI },
    -- Nose
    { id := "nose", box := AABB.mkBox (cx - 10) (y0 + 76) noseZ0 20 32 18
      prim := .roundedBox 6, mat := style.skin, support := .floatingUI },
    -- Friendly smile bar below nose
    { id := "mouth", box := AABB.mkBox (cx - 28) (y0 + 44) eyeZ0 56 14 10
      prim := .roundedBox 4, mat := Mat.solid 176 74 72 520 40, support := .floatingUI }
  ]
  mkKinematic id (.swing .Y ⟨cx, y0 + 100, cz⟩ bound freqMHz phaseMrad) (.supportedBy neckId) headParts

/-- Convert `HeldProp` to a verified `NoodleProp` carried smoothly on a wavy noodle hand. -/
private def HeldProp.toNoodleProp : HeldProp → NoodleProp
  | .none => .none
  | .cocktailShaker => .cocktailShaker
  | .cocktailGlass c => .cocktailGlass c
  | .scannerPad g => .scannerPad g

/-- Construct a formally verified Noodly Arm element whose `box` equals its exact `sweptNoodleAABB`. -/
def mkNoodleArmElem (id torsoId : String) (shoulder handBase : Vec3)
    (ampX ampY ampZ rTube rHand freqMHz phaseMrad waveCycles : Nat)
    (armMat : Material) (skinMat : Material) (prop : NoodleProp := .none) : Element :=
  let swept := sweptNoodleAABB shoulder handBase ampX ampY ampZ rTube rHand prop.radiusMm prop.topPadMm
  { id := id
    box := swept
    prim := .noodleArm shoulder handBase ampX ampY ampZ rTube rHand freqMHz phaseMrad waveCycles skinMat.color prop
    mat := armMat
    anim := .none
    support := .attachedTo torsoId }

/--
  Build a full standing articulated animated character grounded at `y = 0`,
  centered at `(cx, cz)`, facing `+Z` or `-Z`, with **provably collision-free Noodly Arms**!
  - Legs, shoes, pelvis, torso, front apron/bowtie, neck
  - Head rigidly turning on Y-axis (`deg20`)
  - Left & Right undulating rubber-hose Noodly Arms (`Primitive.noodleArm`), pinned flush at shoulders
    and formally proven via `noodle_convex_wave_sound` to NEVER clip torso, head, or surroundings!
  - Optional handheld prop (cocktail shaker, glowing cocktail glass, or scanner pad) riding on hand tip!
-/
def mkStandingCharacter (id : String) (cx cz : Int) (facingPosZ : Bool)
    (style : CharStyle) (prop : HeldProp)
    (armFreqMHz : Nat := 1800) (phaseMrad : Nat := 0)
    (_armBound : AngleBound := .deg20) : SceneNode :=
  let dir : Int := if facingPosZ then 1 else -1
  let shoeZ0 := if facingPosZ then cz - 60 else cz - 105
  let frontZ0 := if facingPosZ then cz + 95 else cz - 115
  let bowZ0 := if facingPosZ then cz + 95 else cz - 117
  let nProp := prop.toNoodleProp
  let rTube : Nat := 24
  let rHand : Nat := 32
  let handYR : Int := match prop with
    | .cocktailShaker => 1220
    | .cocktailGlass _ => 1340
    | .scannerPad _ => 1260
    | .none => 1400
  let armL := mkNoodleArmElem "arm_l" "torso"
    ⟨cx - 165 - Int.ofNat rTube, 1330, cz⟩
    ⟨cx - 335, 1370, cz + dir * 165⟩
    105 170 85 rTube rHand armFreqMHz (phaseMrad + 1400) 1950
    style.shirt style.skin .none
  let armR := mkNoodleArmElem "arm_r" "torso"
    ⟨cx + 165 + Int.ofNat rTube, 1330, cz⟩
    ⟨cx + 335, handYR, cz + dir * 185⟩
    105 155 85 rTube rHand (armFreqMHz + 260) phaseMrad 1850
    style.shirt style.skin nProp
  mkZone id [
    -- Shoes grounded on y = 0
    .leaf { id := "shoe_l", box := AABB.mkBox (cx - 125) 0 shoeZ0 96 68 165
            prim := .roundedBox 16, mat := style.shoes, support := .grounded },
    .leaf { id := "shoe_r", box := AABB.mkBox (cx + 29) 0 shoeZ0 96 68 165
            prim := .roundedBox 16, mat := style.shoes, support := .grounded },
    -- Legs resting flush on shoes
    .leaf { id := "leg_l", box := AABB.mkCylY (cx - 77) 68 cz 44 742
            prim := .cylinder .Y 18, mat := style.pants, support := .supportedBy "shoe_l" },
    .leaf { id := "leg_r", box := AABB.mkCylY (cx + 77) 68 cz 44 742
            prim := .cylinder .Y 18, mat := style.pants, support := .supportedBy "shoe_r" },
    -- Pelvis touching legs flush at y = 810
    .leaf { id := "pelvis", box := AABB.mkBox (cx - 138) 810 (cz - 82) 276 116 164
            prim := .roundedBox 18, mat := style.pants, support := .attachedTo "leg_l" },
    -- Torso resting flush on pelvis (y = 926 .. 1406)
    .leaf { id := "torso", box := AABB.mkBox (cx - 165) 926 (cz - 95) 330 480 190
            prim := .roundedBox 24, mat := style.shirt, support := .supportedBy "pelvis" },
    -- Apron / front lapel accent strictly flush on front face of torso
    .leaf { id := "front_accent", box := AABB.mkBox (cx - 118) 934 frontZ0 236 330 20
            prim := .roundedBox 6, mat := style.accent, support := .attachedTo "torso" },
    -- Bowtie / collar badge above apron
    .leaf { id := "bowtie", box := AABB.mkBox (cx - 46) 1330 bowZ0 92 38 22
            prim := .roundedBox 6, mat := style.accent, support := .attachedTo "torso" },
    -- Neck resting flush on torso
    .leaf { id := "neck", box := AABB.mkCylY cx 1406 cz 46 54
            prim := .cylinder .Y 16, mat := style.skin, support := .supportedBy "torso" },
    -- Animated Head turning left & right smoothly
    mkHeadGroup "head_grp" "neck" cx 1460 cz facingPosZ style (armFreqMHz / 2 + 250) phaseMrad .deg20,
    -- Formally Verified Undulating Noodly Arms!
    .leaf armL,
    .leaf armR
  ]

/--
  Build a complete Bar Stool + Seated Animated Patron (facing `-Z` toward the bar!)
  with expressive, provably collision-free Noodly Arms waving & toasting a martini glass!
-/
def mkSeatedPatronOnStool (id : String) (cx cz : Int) (style : CharStyle)
    (drinkColor : RGB) (seatMat : Material) (freqMHz phaseMrad : Nat) : SceneNode :=
  let rTube : Nat := 22
  let rHand : Nat := 30
  let armL := mkNoodleArmElem "arm_l" "torso"
    ⟨cx - 156 - Int.ofNat rTube, 1230, cz⟩
    ⟨cx - 315, 1285, cz - 165⟩
    95 145 75 rTube rHand freqMHz (phaseMrad + 1200) 1900
    style.shirt style.skin .none
  let armR := mkNoodleArmElem "arm_r" "torso"
    ⟨cx + 156 + Int.ofNat rTube, 1230, cz⟩
    ⟨cx + 315, 1185, cz - 185⟩
    95 135 75 rTube rHand (freqMHz + 240) phaseMrad 1850
    style.shirt style.skin (.cocktailGlass drinkColor)
  mkZone id [
    -- Bar Stool (height = 720mm, grounded at y = 0)
    .leaf { id := "stool_base", box := AABB.mkCylY cx 0 cz 205 24
            prim := .cylinder .Y 24, mat := Mat.chrome, support := .grounded },
    .leaf { id := "stool_stem_lo", box := AABB.mkCylY cx 24 cz 32 216
            prim := .cylinder .Y 18, mat := Mat.chrome, support := .supportedBy "stool_base" },
    .leaf { id := "stool_footrest", box := AABB.mkCylY cx 240 cz 188 30
            prim := .torus .Y 160, mat := Mat.brass, support := .supportedBy "stool_stem_lo" },
    .leaf { id := "stool_stem_hi", box := AABB.mkCylY cx 270 cz 32 390
            prim := .cylinder .Y 18, mat := Mat.chrome, support := .supportedBy "stool_footrest" },
    .leaf { id := "stool_seat", box := AABB.mkCylY cx 660 cz 196 60
            prim := .cylinder .Y 24, mat := seatMat, support := .supportedBy "stool_stem_hi" },
    -- Patron Pelvis resting flush on stool seat (y = 720 .. 836)
    .leaf { id := "pelvis", box := AABB.mkBox (cx - 134) 720 (cz - 104) 268 116 208
            prim := .roundedBox 18, mat := style.pants, support := .supportedBy "stool_seat" },
    -- Thighs extending forward (-Z) strictly outside pelvis
    .leaf { id := "thigh_l", box := AABB.mkBox (cx - 126) 724 (cz - 332) 94 102 228
            prim := .capsule .Z, mat := style.pants, support := .attachedTo "pelvis" },
    .leaf { id := "thigh_r", box := AABB.mkBox (cx + 32) 724 (cz - 332) 94 102 228
            prim := .capsule .Z, mat := style.pants, support := .attachedTo "pelvis" },
    -- Shins hanging cleanly in front of stool base (cz - 328 .. cz - 242 < cz - 205!)
    .leaf { id := "shin_l", box := AABB.mkBox (cx - 122) 316 (cz - 328) 86 408 86
            prim := .cylinder .Y 16, mat := style.pants, support := .attachedTo "thigh_l" },
    .leaf { id := "shin_r", box := AABB.mkBox (cx + 36) 316 (cz - 328) 86 408 86
            prim := .cylinder .Y 16, mat := style.pants, support := .attachedTo "thigh_r" },
    -- Shoes at footrest level
    .leaf { id := "shoe_l", box := AABB.mkBox (cx - 124) 252 (cz - 388) 90 64 146
            prim := .roundedBox 14, mat := style.shoes, support := .attachedTo "shin_l" },
    .leaf { id := "shoe_r", box := AABB.mkBox (cx + 34) 252 (cz - 388) 90 64 146
            prim := .roundedBox 14, mat := style.shoes, support := .attachedTo "shin_r" },
    -- Torso resting flush on pelvis (y = 836 .. 1296)
    .leaf { id := "torso", box := AABB.mkBox (cx - 156) 836 (cz - 92) 312 460 184
            prim := .roundedBox 24, mat := style.shirt, support := .supportedBy "pelvis" },
    -- Neck
    .leaf { id := "neck", box := AABB.mkCylY cx 1296 cz 44 50
            prim := .cylinder .Y 16, mat := style.skin, support := .supportedBy "torso" },
    -- Head looking at bar & turning smoothly
    mkHeadGroup "head_grp" "neck" cx 1346 cz false style (freqMHz / 2 + 200) phaseMrad .deg20,
    -- Formally Verified Undulating Noodly Arms!
    .leaf armL,
    .leaf armR
  ]

/-- Build an empty Bar Stool (same exact architectural geometry as seated patron stools). -/
def mkBarStool (id : String) (cx cz : Int) (seatMat : Material) : SceneNode :=
  mkZone id [
    .leaf { id := "base", box := AABB.mkCylY cx 0 cz 205 24
            prim := .cylinder .Y 24, mat := Mat.chrome, support := .grounded },
    .leaf { id := "stem_lo", box := AABB.mkCylY cx 24 cz 32 216
            prim := .cylinder .Y 18, mat := Mat.chrome, support := .supportedBy "base" },
    .leaf { id := "footrest", box := AABB.mkCylY cx 240 cz 188 30
            prim := .torus .Y 160, mat := Mat.brass, support := .supportedBy "stem_lo" },
    .leaf { id := "stem_hi", box := AABB.mkCylY cx 270 cz 32 390
            prim := .cylinder .Y 18, mat := Mat.chrome, support := .supportedBy "footrest" },
    .leaf { id := "seat", box := AABB.mkCylY cx 660 cz 196 60
            prim := .cylinder .Y 24, mat := seatMat, support := .supportedBy "stem_hi" }
  ]

/-- Build a seated character on a bench of height `seatY` (default 460mm), facing `+Z` or `-Z`. -/
def mkSeatedBenchGuest (id : String) (cx cz seatY : Int) (facingPosZ : Bool)
    (style : CharStyle) (freqMHz phaseMrad : Nat) : SceneNode :=
  let thighZ0 := if facingPosZ then cz + 104 else cz - 314
  let shinZ0  := if facingPosZ then cz + 230 else cz - 310
  let shoeZ0  := if facingPosZ then cz + 230 else cz - 372
  let armZ0   := if facingPosZ then cz + 36 else cz - 206
  let handZ0  := if facingPosZ then cz + 206 else cz - 266
  let leftArmParts : List Element := [
    { id := "upper", box := AABB.mkBox (cx - 228) (seatY + 300) (cz - 36) 74 230 72
      prim := .capsule .Y, mat := style.shirt, support := .floatingUI },
    { id := "forearm", box := AABB.mkBox (cx - 224) (seatY + 236) armZ0 66 64 170
      prim := .capsule .Z, mat := style.shirt, support := .floatingUI },
    { id := "hand", box := AABB.mkBox (cx - 222) (seatY + 238) handZ0 60 60 60
      prim := .sphere 14, mat := style.skin, support := .floatingUI }
  ]
  let rightArmParts : List Element := [
    { id := "upper", box := AABB.mkBox (cx + 154) (seatY + 300) (cz - 36) 74 230 72
      prim := .capsule .Y, mat := style.shirt, support := .floatingUI },
    { id := "forearm", box := AABB.mkBox (cx + 158) (seatY + 236) armZ0 66 64 170
      prim := .capsule .Z, mat := style.shirt, support := .floatingUI },
    { id := "hand", box := AABB.mkBox (cx + 162) (seatY + 238) handZ0 60 60 60
      prim := .sphere 14, mat := style.skin, support := .floatingUI }
  ]
  mkZone id [
    -- Shoes grounded at y = 0!
    .leaf { id := "shoe_l", box := AABB.mkBox (cx - 120) 0 shoeZ0 86 64 142
            prim := .roundedBox 14, mat := style.shoes, support := .grounded },
    .leaf { id := "shoe_r", box := AABB.mkBox (cx + 34) 0 shoeZ0 86 64 142
            prim := .roundedBox 14, mat := style.shoes, support := .grounded },
    -- Shins standing on shoes up to seatY
    .leaf { id := "shin_l", box := AABB.mkBox (cx - 116) 64 shinZ0 80 (seatY - 64) 80
            prim := .cylinder .Y 16, mat := style.pants, support := .supportedBy "shoe_l" },
    .leaf { id := "shin_r", box := AABB.mkBox (cx + 36) 64 shinZ0 80 (seatY - 64) 80
            prim := .cylinder .Y 16, mat := style.pants, support := .supportedBy "shoe_r" },
    -- Thighs touching shins flush at seatY (y = seatY .. seatY+96)
    .leaf { id := "thigh_l", box := AABB.mkBox (cx - 120) seatY thighZ0 88 96 210
            prim := .capsule .Z, mat := style.pants, support := .attachedTo "shin_l" },
    .leaf { id := "thigh_r", box := AABB.mkBox (cx + 32) seatY thighZ0 88 96 210
            prim := .capsule .Z, mat := style.pants, support := .attachedTo "shin_r" },
    -- Pelvis touching thighs flush
    .leaf { id := "pelvis", box := AABB.mkBox (cx - 132) seatY (cz - 104) 264 112 208
            prim := .roundedBox 18, mat := style.pants, support := .attachedTo "thigh_l" },
    -- Torso
    .leaf { id := "torso", box := AABB.mkBox (cx - 154) (seatY + 112) (cz - 90) 308 446 180
            prim := .roundedBox 24, mat := style.shirt, support := .supportedBy "pelvis" },
    -- Neck
    .leaf { id := "neck", box := AABB.mkCylY cx (seatY + 558) cz 44 48
            prim := .cylinder .Y 16, mat := style.skin, support := .supportedBy "torso" },
    -- Head
    mkHeadGroup "head_grp" "neck" cx (seatY + 606) cz facingPosZ style (freqMHz / 2 + 250) phaseMrad .deg20,
    -- Arms
    mkKinematic "arm_l" (.swing .X ⟨cx - 191, seatY + 490, cz⟩ .deg15 freqMHz phaseMrad)
      (.attachedTo "torso") leftArmParts,
    mkKinematic "arm_r" (.swing .X ⟨cx + 191, seatY + 490, cz⟩ .deg15 (freqMHz + 200) (phaseMrad + 1400))
      (.attachedTo "torso") rightArmParts
  ]

/-- Build a complete Booth Bench + Seated Animated Guest with provably collision-free Noodly Arms! -/
def mkBoothBenchWithGuest (id : String) (cx benchMinZ : Int) (facingPosZ : Bool)
    (benchMat : Material) (style : CharStyle) (freqMHz phaseMrad : Nat) : SceneNode :=
  let seatY : Int := 460
  let dir : Int := if facingPosZ then 1 else -1
  let cz : Int := if facingPosZ then benchMinZ + 380 else benchMinZ + 140
  let backZ0 : Int := if facingPosZ then benchMinZ else benchMinZ + 340
  let thighZ0 := if facingPosZ then cz + 104 else cz - 314
  let shinZ0  := if facingPosZ then cz + 230 else cz - 310
  let shoeZ0  := if facingPosZ then cz + 230 else cz - 372
  let rTube : Nat := 22
  let rHand : Nat := 30
  let armL := mkNoodleArmElem "arm_l" "torso"
    ⟨cx - 154 - Int.ofNat rTube, seatY + 490, cz⟩
    ⟨cx - 305, seatY + 510, cz + dir * 165⟩
    85 130 65 rTube rHand freqMHz phaseMrad 1850
    style.shirt style.skin .none
  let armR := mkNoodleArmElem "arm_r" "torso"
    ⟨cx + 154 + Int.ofNat rTube, seatY + 490, cz⟩
    ⟨cx + 305, seatY + 520, cz + dir * 165⟩
    85 135 65 rTube rHand (freqMHz + 220) (phaseMrad + 1400) 1900
    style.shirt style.skin .none
  mkZone id [
    -- Booth Bench Base & High Backrest (width = 2000mm, depth = 520mm)
    .leaf { id := "bench_base", box := AABB.mkBox (cx - 1000) 0 benchMinZ 2000 seatY 520
            prim := .roundedBox 16, mat := benchMat, support := .grounded },
    .leaf { id := "bench_back", box := AABB.mkBox (cx - 1000) seatY backZ0 2000 720 180
            prim := .roundedBox 22, mat := benchMat, support := .supportedBy "bench_base" },
    -- Guest Shoes grounded at y = 0 strictly in front of bench!
    .leaf { id := "shoe_l", box := AABB.mkBox (cx - 120) 0 shoeZ0 86 64 142
            prim := .roundedBox 14, mat := style.shoes, support := .grounded },
    .leaf { id := "shoe_r", box := AABB.mkBox (cx + 34) 0 shoeZ0 86 64 142
            prim := .roundedBox 14, mat := style.shoes, support := .grounded },
    -- Guest Shins standing on shoes up to seatY
    .leaf { id := "shin_l", box := AABB.mkBox (cx - 116) 64 shinZ0 80 (seatY - 64) 80
            prim := .cylinder .Y 16, mat := style.pants, support := .supportedBy "shoe_l" },
    .leaf { id := "shin_r", box := AABB.mkBox (cx + 36) 64 shinZ0 80 (seatY - 64) 80
            prim := .cylinder .Y 16, mat := style.pants, support := .supportedBy "shoe_r" },
    -- Guest Thighs touching shins flush at seatY
    .leaf { id := "thigh_l", box := AABB.mkBox (cx - 120) seatY thighZ0 88 96 210
            prim := .capsule .Z, mat := style.pants, support := .attachedTo "shin_l" },
    .leaf { id := "thigh_r", box := AABB.mkBox (cx + 32) seatY thighZ0 88 96 210
            prim := .capsule .Z, mat := style.pants, support := .attachedTo "shin_r" },
    -- Guest Pelvis resting flush on bench_base!
    .leaf { id := "pelvis", box := AABB.mkBox (cx - 132) seatY (cz - 104) 264 112 208
            prim := .roundedBox 18, mat := style.pants, support := .supportedBy "bench_base" },
    -- Torso
    .leaf { id := "torso", box := AABB.mkBox (cx - 154) (seatY + 112) (cz - 90) 308 446 180
            prim := .roundedBox 24, mat := style.shirt, support := .supportedBy "pelvis" },
    -- Neck
    .leaf { id := "neck", box := AABB.mkCylY cx (seatY + 558) cz 44 48
            prim := .cylinder .Y 16, mat := style.skin, support := .supportedBy "torso" },
    -- Animated Head
    mkHeadGroup "head_grp" "neck" cx (seatY + 606) cz facingPosZ style (freqMHz / 2 + 250) phaseMrad .deg20,
    -- Formally Verified Undulating Noodly Arms!
    .leaf armL,
    .leaf armR
  ]

/-- Build a multi-part Martini Cocktail Glass resting flush on `y0`. -/
def mkMartiniGlass (id : String) (cx y0 cz : Int) (liquidCol : RGB) (supportMode : SupportMode) : SceneNode :=
  mkKinematic id .none supportMode [
    { id := "foot", box := AABB.mkCylY cx y0 cz 38 10
      prim := .cylinder .Y 18, mat := Mat.glass 230 245 255 560, support := .floatingUI },
    { id := "stem", box := AABB.mkCylY cx (y0 + 10) cz 8 86
      prim := .cylinder .Y 14, mat := Mat.glass 230 245 255 560, support := .floatingUI },
    { id := "bowl", box := AABB.mkCylY cx (y0 + 96) cz 54 68
      prim := .cone .Y true 22, mat := Mat.liquid liquidCol.r liquidCol.g liquidCol.b 600, support := .floatingUI },
    { id := "olive", box := AABB.mkSphere cx (y0 + 174) cz 10
      prim := .sphere 12, mat := Mat.solid 110 154 56 350 20, support := .floatingUI }
  ]

/-- Build a multi-part Liquor Bottle resting flush on `y0`. -/
def mkLiquorBottle (id : String) (cx y0 cz : Int) (bodyH : Int)
    (glassCol : RGB) (capMat : Material) (supportMode : SupportMode) : SceneNode :=
  mkKinematic id .none supportMode [
    { id := "body", box := AABB.mkCylY cx y0 cz 42 bodyH
      prim := .cylinder .Y 20, mat := Mat.liquid glassCol.r glassCol.g glassCol.b 280, support := .floatingUI },
    { id := "shoulder", box := AABB.mkCylY cx (y0 + bodyH) cz 38 34
      prim := .cone .Y false 20, mat := Mat.liquid glassCol.r glassCol.g glassCol.b 280, support := .floatingUI },
    { id := "neck", box := AABB.mkCylY cx (y0 + bodyH + 34) cz 15 62
      prim := .cylinder .Y 16, mat := Mat.glass glassCol.r glassCol.g glassCol.b 580, support := .floatingUI },
    { id := "cap", box := AABB.mkCylY cx (y0 + bodyH + 96) cz 17 24
      prim := .cylinder .Y 16, mat := capMat, support := .floatingUI }
  ]

/-- Build a Hanging Warm Pendant Lamp flush with the ceiling at `ceilY`. -/
def mkPendantLamp (id : String) (cx ceilY cz : Int) (cordLen : Int)
    (shadeMat : Material) (glowCol : RGB := ⟨255, 218, 150⟩) : SceneNode :=
  let canopyH : Int := 26
  let shadeH  : Int := 160
  let bulbH   : Int := 64
  let cordTop := ceilY - canopyH
  let shadeTop := cordTop - cordLen
  let bulbTop := shadeTop - shadeH
  mkZone id [
    .leaf { id := "canopy", box := AABB.mkCylY cx (ceilY - canopyH) cz 68 canopyH
            prim := .cylinder .Y 18, mat := Mat.brass, support := .ceilingHung },
    .leaf { id := "cord", box := AABB.mkCylY cx shadeTop cz 8 cordLen
            prim := .cylinder .Y 10, mat := Mat.darkMetal, support := .attachedTo "canopy" },
    .leaf { id := "shade", box := AABB.mkCylY cx bulbTop cz 165 shadeH
            prim := .cone .Y false 24, mat := shadeMat, support := .attachedTo "cord" },
    .leaf { id := "bulb", box := AABB.mkCylY cx (bulbTop - bulbH) cz 46 bulbH
            prim := .sphere 16, mat := Mat.lampGlow glowCol.r glowCol.g glowCol.b 2800,
            support := .attachedTo "shade", castShadow := false }
  ]

/-- Build a rigidly spinning 4-blade brass & mahogany ceiling fan flush with `ceilY`. -/
def mkCeilingFan (id : String) (cx ceilY cz : Int) (bladeLen : Int := 560)
    (speedMrad : Int := 1400) : SceneNode :=
  let hubY0 := ceilY - 340
  let bladeY0 := hubY0 + 36
  let bladeParts : List Element := [
    { id := "hub", box := AABB.mkCylY cx hubY0 cz 96 100
      prim := .cylinder .Y 22, mat := Mat.brass, support := .floatingUI },
    { id := "blade_px", box := AABB.mkBox (cx + 96) bladeY0 (cz - 68) bladeLen 18 136
      prim := .roundedBox 6, mat := Mat.mahogany, support := .floatingUI },
    { id := "blade_nx", box := AABB.mkBox (cx - 96 - bladeLen) bladeY0 (cz - 68) bladeLen 18 136
      prim := .roundedBox 6, mat := Mat.mahogany, support := .floatingUI },
    { id := "blade_pz", box := AABB.mkBox (cx - 68) bladeY0 (cz + 96) 136 18 bladeLen
      prim := .roundedBox 6, mat := Mat.mahogany, support := .floatingUI },
    { id := "blade_nz", box := AABB.mkBox (cx - 68) bladeY0 (cz - 96 - bladeLen) 136 18 bladeLen
      prim := .roundedBox 6, mat := Mat.mahogany, support := .floatingUI }
  ]
  mkZone id [
    .leaf { id := "mount", box := AABB.mkCylY cx (ceilY - 30) cz 85 30
            prim := .cylinder .Y 18, mat := Mat.brass, support := .ceilingHung },
    .leaf { id := "rod", box := AABB.mkCylY cx (hubY0 + 100) cz 22 (ceilY - 30 - (hubY0 + 100))
            prim := .cylinder .Y 14, mat := Mat.brass, support := .attachedTo "mount" },
    mkKinematic "rotor" (.spin .Y ⟨cx, bladeY0, cz⟩ speedMrad 0) (.attachedTo "rod") bladeParts
  ]

end Veri3D.Components
