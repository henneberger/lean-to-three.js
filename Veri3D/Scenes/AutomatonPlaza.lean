/-
  Veri3D.Scenes.AutomatonPlaza
  Scene 3: "VeriCity Automaton Courtyard" — Sunlit Architectural Clockwork Plaza with
  6.2m Clock Tower (Swinging Brass Pendulum + Independently Spinning Hour/Minute Hands
  on Separated Z-Planes — Zero Z-Fighting!), Tiered Stone Fountain with Animated Water Jets,
  Pergola Colonnade, Sculptural Courtyard Trees, Interactive 3D Smart-Plaza Wayfinding Kiosk,
  2 Animated Visitors, and a Hovering Autonomous Guide Drone.

  Formally verified in Lean 4's kernel (`theorem automatonPlaza_verified : SceneValid automatonPlazaScene`).
-/
import Veri3D.Core
import Veri3D.DSL
import Veri3D.Verify
import Veri3D.Components

namespace Veri3D.Scenes

open Veri3D Veri3D.Components

private def plazaRoomBox : AABB := AABB.mkBox (-6000) 0 (-6000) 12000 6400 12000

private def styleVisitorEuler : CharStyle := {
  skin   := Mat.skin 238 192 160
  hair   := Mat.solid 86 52 34 680 40
  shirt  := Mat.fabric 212 96 64
  pants  := Mat.fabric 46 68 96
  shoes  := Mat.leatherBrown
  accent := Mat.solid 242 224 188 700 20
}

private def styleVisitorNoether : CharStyle := {
  skin   := Mat.skin 192 140 104
  hair   := Mat.solid 32 24 24 720 40
  shirt  := Mat.fabric 62 144 114
  pants  := Mat.fabric 58 54 52
  shoes  := Mat.leatherBlack
  accent := Mat.brass
}

/-- Sculptural geometric courtyard tree (trunk + 3 tiered foliage canopies + stone planter). -/
private def mkCourtyardTree (id : String) (cx cz : Int) (scaleH : Int := 0) : SceneNode :=
  mkZone id [
    .leaf { id := "planter", box := AABB.mkBox (cx - 460) 0 (cz - 460) 920 340 920
            prim := .roundedBox 24, mat := Mat.stone 188 182 172, support := .grounded },
    .leaf { id := "soil", box := AABB.mkCylY cx 340 cz 380 40
            prim := .cylinder .Y 20, mat := Mat.woodDark 74 48 30, support := .supportedBy "planter" },
    .leaf { id := "trunk", box := AABB.mkCylY cx 380 cz 120 (1180 + scaleH)
            prim := .cylinder .Y 18, mat := Mat.walnut, support := .supportedBy "soil" },
    .leaf { id := "canopy_1", box := AABB.mkCylY cx (1560 + scaleH) cz 780 540
            prim := .cone .Y false 22, mat := Mat.foliage 54 128 62, support := .supportedBy "trunk" },
    .leaf { id := "canopy_2", box := AABB.mkCylY cx (2100 + scaleH) cz 600 480
            prim := .cone .Y false 22, mat := Mat.foliage 72 156 76, support := .supportedBy "canopy_1" },
    .leaf { id := "canopy_3", box := AABB.mkCylY cx (2580 + scaleH) cz 380 420
            prim := .cone .Y false 20, mat := Mat.foliage 98 182 88, support := .supportedBy "canopy_2" }
  ]

/-- Classic plaza brass street lamp grounded at `y = 0`. -/
private def mkStreetLamp (id : String) (cx cz : Int) : SceneNode :=
  mkZone id [
    .leaf { id := "base", box := AABB.mkCylY cx 0 cz 160 180
            prim := .cylinder .Y 20, mat := Mat.darkMetal, support := .grounded },
    .leaf { id := "post", box := AABB.mkCylY cx 180 cz 46 2380
            prim := .cylinder .Y 16, mat := Mat.darkMetal, support := .supportedBy "base" },
    .leaf { id := "collar", box := AABB.mkCylY cx 2560 cz 110 48
            prim := .cylinder .Y 18, mat := Mat.brass, support := .supportedBy "post" },
    .leaf { id := "globe", box := AABB.mkSphere cx 2778 cz 170
            prim := .sphere 18, mat := Mat.lampGlow 255 232 178 2400,
            support := .supportedBy "collar", castShadow := false }
  ]

/-! ### Zone 1: Central Tiered Stone Water Fountain with 5 Animated Pulsing Water Jets -/

private def centralFountainZone : SceneNode :=
  mkZone "central_fountain_zone" [
    -- Outer stepped basin plinth & rim
    .leaf { id := "step_base", box := AABB.mkCylY 0 0 0 1620 140
            prim := .cylinder .Y 36, mat := Mat.stone 196 190 178, support := .grounded },
    .leaf { id := "basin_wall", box := AABB.mkCylY 0 140 0 1420 380
            prim := .cylinder .Y 36, mat := Mat.stone 212 206 194, support := .supportedBy "step_base" },
    -- Shimmering water surface flush on top of basin
    .leaf { id := "water_pool", box := AABB.mkCylY 0 520 0 1280 56
            prim := .cylinder .Y 32, mat := Mat.water, support := .supportedBy "basin_wall", castShadow := false },
    -- Central stone pedestal & upper tier bowl
    .leaf { id := "mid_pedestal", box := AABB.mkCylY 0 576 0 360 560
            prim := .cylinder .Y 24, mat := Mat.stone 204 198 186, support := .supportedBy "water_pool" },
    .leaf { id := "upper_bowl", box := AABB.mkCylY 0 1136 0 720 140
            prim := .cylinder .Y 28, mat := Mat.stone 218 212 200, support := .supportedBy "mid_pedestal" },
    .leaf { id := "brass_spire", box := AABB.mkCylY 0 1276 0 160 360
            prim := .cone .Y false 20, mat := Mat.brass, support := .supportedBy "upper_bowl" },
    -- Central Tall Animated Water Jet (pulseY!)
    .leaf { id := "jet_center", box := AABB.mkCylY 0 1636 0 68 920
            prim := .cylinder .Y 16, mat := Mat.water,
            anim := .pulseY 220 1800 0,
            support := .supportedBy "brass_spire", castShadow := false },
    -- 4 Symmetric Radial Animated Water Jets rising from the lower pool!
    .leaf { id := "jet_n", box := AABB.mkCylY 0 576 (-920) 48 680
            prim := .cylinder .Y 14, mat := Mat.water,
            anim := .pulseY 160 1550 400,
            support := .supportedBy "water_pool", castShadow := false },
    .leaf { id := "jet_s", box := AABB.mkCylY 0 576 920 48 680
            prim := .cylinder .Y 14, mat := Mat.water,
            anim := .pulseY 160 1550 1900,
            support := .supportedBy "water_pool", castShadow := false },
    .leaf { id := "jet_e", box := AABB.mkCylY 920 576 0 48 680
            prim := .cylinder .Y 14, mat := Mat.water,
            anim := .pulseY 160 1550 1150,
            support := .supportedBy "water_pool", castShadow := false },
    .leaf { id := "jet_w", box := AABB.mkCylY (-920) 576 0 48 680
            prim := .cylinder .Y 14, mat := Mat.water,
            anim := .pulseY 160 1550 2650,
            support := .supportedBy "water_pool", castShadow := false }
  ]

/-! ### Zone 2: Grand 6.2m Clockwork Tower (Swinging Pendulum + Separated-Z Clock Hands!) -/

private def clockTowerZone : SceneNode :=
  let tz : Int := -4500
  let clockCy : Int := 3960
  -- Pendulum swinging ±15° around (0, 2060, tz) strictly INSIDE the archway between the 4 pillars!
  let pendulumParts : List Element := [
    { id := "pend_rod", box := AABB.mkBox (-24) 760 (tz - 24) 48 1300 48
      prim := .cylinder .Y 14, mat := Mat.brass, support := .floatingUI },
    { id := "pend_bob", box := AABB.mkCylY 0 500 tz 150 260
      prim := .sphere 20, mat := Mat.brass, support := .floatingUI }
  ]
  -- Hour hand strictly in Z ∈ [tz + 722, tz + 754] (hub flush at 754, blade ends at 744 -> 14mm separation from minute blade!)
  let hourHandParts : List Element := [
    { id := "hour_hub", box := AABB.mkBox (-46) (clockCy - 46) (tz + 722) 92 92 32
      prim := .cylinder .Z 18, mat := Mat.brass, support := .floatingUI },
    { id := "hour_arm", box := AABB.mkBox (-26) (clockCy + 46) (tz + 724) 52 290 20
      prim := .roundedBox 6, mat := Mat.darkMetal, support := .floatingUI }
  ]
  -- Minute hand strictly in Z ∈ [tz + 754, tz + 780] (blade starts at 758 -> 0 Z-fighting!)
  let minuteHandParts : List Element := [
    { id := "min_hub", box := AABB.mkBox (-36) (clockCy - 36) (tz + 754) 72 72 26
      prim := .cylinder .Z 18, mat := Mat.brass, support := .floatingUI },
    { id := "min_arm", box := AABB.mkBox (-18) (clockCy + 36) (tz + 758) 36 420 20
      prim := .roundedBox 6, mat := Mat.leatherRed, support := .floatingUI }
  ]
  mkZone "clock_tower_zone" [
    -- 4 Massive Corner Stone Pillars forming an open ground-floor Pendulum Archway!
    .leaf { id := "pillar_nw", box := AABB.mkBox (-940) 0 (tz - 940) 340 2120 340
            prim := .roundedBox 14, mat := Mat.stone 186 178 164, support := .grounded },
    .leaf { id := "pillar_ne", box := AABB.mkBox 600 0 (tz - 940) 340 2120 340
            prim := .roundedBox 14, mat := Mat.stone 186 178 164, support := .grounded },
    .leaf { id := "pillar_sw", box := AABB.mkBox (-940) 0 (tz + 600) 340 2120 340
            prim := .roundedBox 14, mat := Mat.stone 186 178 164, support := .grounded },
    .leaf { id := "pillar_se", box := AABB.mkBox 600 0 (tz + 600) 340 2120 340
            prim := .roundedBox 14, mat := Mat.stone 186 178 164, support := .grounded },
    -- Brass pendulum back-bracket strictly behind pendulum Z-plane (Z invariant under Z-swing!)
    .leaf { id := "pend_pivot", box := AABB.mkBox (-90) 1960 (tz - 240) 180 160 90
            prim := .roundedBox 10, mat := Mat.brass, support := .attachedTo "arch_lintel" },
    mkKinematic "pendulum" (.swing .Z ⟨0, 2060, tz⟩ .deg15 1100 0) (.attachedTo "pend_pivot") pendulumParts,
    -- Archway Lintel Deck resting across all 4 pillars (y = 2120..2280)
    .leaf { id := "arch_lintel", box := AABB.mkBox (-1020) 2120 (tz - 1020) 2040 160 2040
            prim := .roundedBox 16, mat := Mat.stone 204 196 182, support := .attachedTo "pillar_sw" },
    -- Mid & Upper Clock Tower Shaft (y = 2280..4860)
    .leaf { id := "tower_shaft", box := AABB.mkBox (-760) 2280 (tz - 760) 1520 2580 1440
            prim := .roundedBox 18, mat := Mat.stone 216 208 194, support := .supportedBy "arch_lintel" },
    -- Plaza Clockwork Sign flush on front of tower shaft
    .leaf { id := "tower_sign", box := AABB.mkBox (-640) 2440 (tz + 680) 1280 420 56
            prim := .guiSign "VERICITY CLOCK" "FORMALLY VERIFIED TIME" ⟨255, 194, 72⟩ .posZ
            mat := Mat.darkMetal, support := .attachedTo "tower_shaft", castShadow := false },
    -- White Marble Circular Clock Dial flush on front of shaft (`z = tz+680 .. tz+722`)
    .leaf { id := "clock_dial", box := AABB.mkBox (-560) (clockCy - 560) (tz + 680) 1120 1120 42
            prim := .cylinder .Z 36, mat := Mat.marbleWhite, support := .attachedTo "tower_shaft" },
    -- Carved Brass 12 / 3 / 6 / 9 Hour Index Markers (strictly outside hour_hand sweep R<=340 and behind minute_hand Z>=754!)
    .leaf { id := "mark_12", box := AABB.mkBox (-24) (clockCy + 410) (tz + 722) 48 110 22
            prim := .roundedBox 4, mat := Mat.brass, support := .attachedTo "clock_dial" },
    .leaf { id := "mark_6",  box := AABB.mkBox (-24) (clockCy - 520) (tz + 722) 48 110 22
            prim := .roundedBox 4, mat := Mat.brass, support := .attachedTo "clock_dial" },
    .leaf { id := "mark_3",  box := AABB.mkBox 410 (clockCy - 24) (tz + 722) 110 48 22
            prim := .roundedBox 4, mat := Mat.brass, support := .attachedTo "clock_dial" },
    .leaf { id := "mark_9",  box := AABB.mkBox (-520) (clockCy - 24) (tz + 722) 110 48 22
            prim := .roundedBox 4, mat := Mat.brass, support := .attachedTo "clock_dial" },
    -- Independently Spinning Hour & Minute Hands on strictly separated Z-planes!
    mkKinematic "hour_hand" (.spin .Z ⟨0, clockCy, tz + 735⟩ (-240) 900) (.attachedTo "clock_dial") hourHandParts,
    mkKinematic "minute_hand" (.spin .Z ⟨0, clockCy, tz + 767⟩ (-960) 0) (.attachedTo "hour_hand") minuteHandParts,
    -- Cornice & Pyramidal Spire Roof (y = 4860..6160)
    .leaf { id := "tower_cornice", box := AABB.mkBox (-920) 4860 (tz - 920) 1840 160 1840
            prim := .roundedBox 14, mat := Mat.brass, support := .supportedBy "tower_shaft" },
    .leaf { id := "tower_spire", box := AABB.mkCylY 0 5020 tz 820 1120
            prim := .cone .Y false 8, mat := Mat.solid 48 134 118 420 620, support := .supportedBy "tower_cornice" }
  ]

/-! ### Zone 3: Interactive 3D Smart-Plaza Wayfinding Kiosk -/

private def wayfindingKioskZone : SceneNode :=
  let kioskBtns : List SceneNode :=
    guiButtonGridZ "kiosk" "kiosk_body" 2620 1280 2640 310 110 32 36 28 2 [
      ("FOUNTAIN", "plaza_fountain", ⟨64, 212, 248⟩),
      ("CLOCK",    "plaza_clock",    ⟨255, 188, 64⟩),
      ("GARDEN",   "plaza_garden",   ⟨78, 216, 114⟩),
      ("DRONE",    "plaza_drone",    ⟨192, 114, 255⟩)
    ]
  mkZone "wayfinding_kiosk_zone" ([
    .leaf { id := "kiosk_base", box := AABB.mkBox 2480 0 2260 1180 220 440
            prim := .roundedBox 14, mat := Mat.stone 168 164 158, support := .grounded },
    .leaf { id := "kiosk_body", box := AABB.mkBox 2540 220 2320 1060 1840 320
            prim := .guiPanel "VERICITY 3D KIOSK"
              ["WEATHER: 22°C SUNNY", "FOUNTAIN: ACTIVE", "CLOCKWORK: VERIFIED", "TAP DESTINATION BELOW"]
              ⟨64, 224, 245⟩ ⟨16, 26, 38⟩ .posZ
            mat := Mat.darkMetal, support := .supportedBy "kiosk_base" },
    .leaf { id := "kiosk_canopy", box := AABB.mkBox 2440 2060 2200 1260 110 560
            prim := .roundedBox 14, mat := Mat.brass, support := .supportedBy "kiosk_body" },
    .leaf { id := "kiosk_gauge", box := AABB.mkBox 3600 940 2360 170 860 180
            prim := .guiGauge "AIR" 960 ⟨78, 228, 134⟩ .posZ
            mat := Mat.darkMetal, support := .attachedTo "kiosk_body" }
  ] ++ kioskBtns)

/-! ### Zone 4: West Pergola Colonnade, Bench & Seated Animated Visitor "Noether" -/

private def westPergolaZone : SceneNode :=
  mkZone "west_pergola_zone" [
    -- 4 Stone Pergola Columns
    .leaf { id := "col_nw", box := AABB.mkCylY (-4800) 0 (-1800) 150 2820
            prim := .cylinder .Y 20, mat := Mat.stone 212 204 190, support := .grounded },
    .leaf { id := "col_sw", box := AABB.mkCylY (-4800) 0 1800 150 2820
            prim := .cylinder .Y 20, mat := Mat.stone 212 204 190, support := .grounded },
    .leaf { id := "col_ne", box := AABB.mkCylY (-3200) 0 (-1800) 150 2820
            prim := .cylinder .Y 20, mat := Mat.stone 212 204 190, support := .grounded },
    .leaf { id := "col_se", box := AABB.mkCylY (-3200) 0 1800 150 2820
            prim := .cylinder .Y 20, mat := Mat.stone 212 204 190, support := .grounded },
    -- Timber Overhead Pergola Main Beams
    .leaf { id := "beam_w", box := AABB.mkBox (-4980) 2820 (-2040) 360 180 4080
            prim := .roundedBox 12, mat := Mat.walnut, support := .attachedTo "col_nw" },
    .leaf { id := "beam_e", box := AABB.mkBox (-3380) 2820 (-2040) 360 180 4080
            prim := .roundedBox 12, mat := Mat.walnut, support := .attachedTo "col_ne" },
    -- Cross Rafters resting flush on top of main beams
    .leaf { id := "rafter_1", box := AABB.mkBox (-5060) 3000 (-1700) 2120 120 160
            prim := .roundedBox 8, mat := Mat.walnut, support := .attachedTo "beam_w" },
    .leaf { id := "rafter_2", box := AABB.mkBox (-5060) 3000 (-580) 2120 120 160
            prim := .roundedBox 8, mat := Mat.walnut, support := .attachedTo "beam_w" },
    .leaf { id := "rafter_3", box := AABB.mkBox (-5060) 3000 540 2120 120 160
            prim := .roundedBox 8, mat := Mat.walnut, support := .attachedTo "beam_w" },
    .leaf { id := "rafter_4", box := AABB.mkBox (-5060) 3000 1660 2120 120 160
            prim := .roundedBox 8, mat := Mat.walnut, support := .attachedTo "beam_w" },
    -- Seated Animated Visitor "Noether" relaxing on a walnut bench under the pergola!
    mkBoothBenchWithGuest "pergola_bench_noether" (-4000) (-1100) true
      Mat.walnut styleVisitorNoether 1300 600
  ]

/-! ### Zone 5: East Courtyard Trees, Street Lamp & Standing Animated Visitor "Euler" -/

private def eastGardenZone : SceneNode :=
  mkZone "east_garden_zone" [
    mkCourtyardTree "tree_ne" 4400 (-3600) 260,
    mkCourtyardTree "tree_e"  4600 (-600)  120,
    mkStreetLamp    "lamp_e"  2800 (-2400),
    mkStandingCharacter "visitor_euler" 3100 320 false
      styleVisitorEuler .none 1750 300 .deg20
  ]

/-! ### Zones 6 & 7: Southwest & Northwest Courtyard Trees & Street Lamp -/

private def southGardenZone : SceneNode :=
  mkZone "south_garden_zone" [
    mkCourtyardTree "tree_sw" (-4200) 4200 180,
    mkStreetLamp    "lamp_sw" (-2400) 3200
  ]

private def nwGardenZone : SceneNode :=
  mkZone "nw_garden_zone" [
    mkCourtyardTree "tree_nw" (-4400) (-4200) 240
  ]

/-! ### Zone 7: Autonomous Hovering Guide Drone (Verified Aerial Corridor!) -/

private def guideDroneZone : SceneNode :=
  let cx : Int := 0
  let cy : Int := 3380
  let cz : Int := 2600
  let droneParts : List Element := [
    { id := "chassis", box := AABB.mkSphere cx cy cz 190
      prim := .sphere 22, mat := Mat.solid 236 240 246 240 420, support := .floatingUI },
    { id := "visor", box := AABB.mkBox (cx - 110) (cy - 44) (cz + 190) 220 88 32
      prim := .roundedBox 10, mat := Mat.neon 0 232 255 2400, support := .floatingUI, castShadow := false },
    { id := "thruster_l", box := AABB.mkCylY (cx - 266) (cy - 60) cz 66 120
      prim := .cylinder .Y 18, mat := Mat.brass, support := .floatingUI },
    { id := "thruster_r", box := AABB.mkCylY (cx + 266) (cy - 60) cz 66 120
      prim := .cylinder .Y 18, mat := Mat.brass, support := .floatingUI },
    { id := "halo", box := AABB.mkCylY cx (cy + 200) cz 220 26
      prim := .torus .Y 140, mat := Mat.neon 255 186 58 2200, support := .floatingUI, castShadow := false }
  ]
  mkZone "aerial_drone_zone" [
    mkKinematic "guide_drone" (.oscillate 520 180 220 950 0) .floatingUI droneParts
  ]

/-! ### Complete Scene & Kernel Verification Proof -/

def automatonPlazaScene : Scene := {
  id := "automaton-plaza"
  title := "VeriCity Automaton Courtyard"
  subtitle := "Sunlit Clockwork Plaza with Animated Clock Tower, Fountain Jets, 3D Kiosk & Guide Drone"
  room := {
    interior := plazaRoomBox
    floorMat := { color := ⟨194, 186, 172⟩, roughness := 760, metalness := 30, texture := .stone }
    wallMat  := { color := ⟨170, 198, 224⟩, roughness := 900, metalness := 0, texture := .solid }
    ceilingMat := { color := ⟨132, 186, 236⟩, roughness := 900, metalness := 0, texture := .solid }
    skyColor := ⟨118, 178, 236⟩
    fogColor := ⟨164, 204, 238⟩
    fogDensity := 6
    openSky := true
  }
  ambientColor := ⟨222, 232, 245⟩
  ambientIntensity := 980
  lights := [
    { id := "sun_dir",   kind := .directional ⟨0, 0, 0⟩, pos := ⟨5200, 6200, 4800⟩, color := ⟨255, 242, 214⟩, intensity := 2800, castShadow := true },
    { id := "fountain_g", kind := .point 8000, pos := ⟨0, 1850, 0⟩, color := ⟨118, 228, 255⟩, intensity := 2200, castShadow := false },
    { id := "clock_glow", kind := .point 9000, pos := ⟨0, 4200, -3200⟩, color := ⟨255, 218, 152⟩, intensity := 2400, castShadow := false },
    { id := "kiosk_glow", kind := .point 7000, pos := ⟨3000, 1600, 3200⟩, color := ⟨112, 224, 255⟩, intensity := 1800, castShadow := false }
  ]
  cameras := [
    { id := "hero_plaza",    name := "Grand Courtyard Hero", pos := ⟨950, 2650, 5450⟩,   target := ⟨0, 1650, -1400⟩,   fovDeg := 54 },
    { id := "clock_closeup", name := "Clockwork Tower",      pos := ⟨1450, 3150, -150⟩,  target := ⟨0, 3150, -4500⟩,   fovDeg := 54 },
    { id := "kiosk_view",    name := "3D Wayfinding Kiosk",  pos := ⟨2650, 1550, 4650⟩,  target := ⟨3050, 1250, 2450⟩, fovDeg := 46 },
    { id := "aerial_plaza",  name := "Courtyard Overview",   pos := ⟨-2450, 4450, 5250⟩, target := ⟨0, 1200, -600⟩,    fovDeg := 56 }
  ]
  root := mkZone "automaton_plaza_root" [
    centralFountainZone,
    clockTowerZone,
    wayfindingKioskZone,
    westPergolaZone,
    eastGardenZone,
    southGardenZone,
    nwGardenZone,
    guideDroneZone
  ]
}

set_option maxRecDepth 4096 in
theorem automatonPlaza_verified : SceneValid automatonPlazaScene :=
  checkSceneValid_sound automatonPlazaScene rfl

set_option maxRecDepth 4096 in
theorem automatonPlaza_memory_verified : AllProfilesShadersValid automatonPlazaScene :=
  checkAllProfilesShadersValid_sound automatonPlazaScene rfl

def automatonPlazaVerified : VerifiedScene :=
  { scene := automatonPlazaScene, proof := automatonPlaza_verified, memoryProof := automatonPlaza_memory_verified }

end Veri3D.Scenes
