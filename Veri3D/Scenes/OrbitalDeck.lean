/-
  Veri3D.Scenes.OrbitalDeck
  Scene 2: "Orbital Command Deck" — Sci-Fi 3D Spatial GUI Starship Bridge with
  Central Layered Holographic Solar Orrery (3 orbiting planets + ringed gas giant),
  Interactive 3D Control Consoles, Animated Throttle Levers & Telemetry Gauges,
  Panoramic Bridge Dashboards, Spinning Overhead Sensor Halo, and 2 Animated Officers.

  Formally verified in Lean 4's kernel (`theorem orbitalDeck_verified : SceneValid orbitalDeckScene`).
-/
import Veri3D.Core
import Veri3D.DSL
import Veri3D.Verify
import Veri3D.Components

namespace Veri3D.Scenes

open Veri3D Veri3D.Components

private def deckRoomBox : AABB := AABB.mkBox (-5000) 0 (-4000) 10000 4000 8000

private def styleCaptain : CharStyle := {
  skin   := Mat.skin 218 172 138
  hair   := Mat.solid 42 46 54 680 60
  shirt  := Mat.fabric 28 54 104
  pants  := Mat.fabric 26 30 40
  shoes  := Mat.leatherBlack
  accent := Mat.brass
}

private def styleScienceOfficer : CharStyle := {
  skin   := Mat.skin 176 122 88
  hair   := Mat.solid 24 22 28 720 40
  shirt  := Mat.fabric 24 114 128
  pants  := Mat.fabric 28 32 42
  shoes  := Mat.leatherBlack
  accent := Mat.neon 0 228 255 1500
}

/-! ### Zone 1: Panoramic North Bridge Viewscreen & Telemetry Wall -/

private def mainViewscreenZone : SceneNode :=
  let alertButtons : List SceneNode :=
    guiButtonGridZ "bridge_wall" "right_panel" 1960 1560 (-3880) 360 110 28 40 28 2 [
      ("RED ALERT",  "deck_alert",   ⟨255, 68, 86⟩),
      ("NOMINAL",    "deck_nominal", ⟨56, 236, 168⟩)
    ]
  mkZone "main_viewscreen_zone" ([
    -- Bridge top header sign
    .leaf { id := "deck_banner", box := AABB.mkBox (-2200) 3080 (-4000) 4400 520 64
            prim := .guiSign "USS VERI3D · ORBITAL COMMAND" "LEAN 4 VERIFIED SPATIAL GUI" ⟨64, 224, 255⟩ .posZ
            mat := Mat.darkMetal, support := .wallMounted .north, castShadow := false },
    -- Central panoramic tactical viewscreen
    .leaf { id := "center_screen", box := AABB.mkBox (-1680) 1180 (-4000) 3360 1740 110
            prim := .guiPanel "ORBITAL TELEMETRY · SECTOR 7"
              ["HULL INTEGRITY: 100.0%   |  CLIPS: 0",
               "ORRERY SYNC: LOCKED      |  Z-FIGHT: 0",
               "TRAJECTORY: KEPLER-419   |  PROOF: QED",
               "ALL SWEPT ENVELOPES FORMALLY DISJOINT"]
              ⟨64, 224, 255⟩ ⟨8, 16, 28⟩ .posZ
            mat := Mat.darkMetal, support := .wallMounted .north },
    -- Left reactor & shield gauges panel (text sits cleanly above gauges!)
    .leaf { id := "left_panel", box := AABB.mkBox (-4360) 1180 (-4000) 2480 1740 110
            prim := .guiPanel "PROPULSION & SHIELDS"
              ["CORE: 412 K  |  GRAV: 1.00 G"]
              ⟨255, 184, 56⟩ ⟨10, 16, 26⟩ .posZ
            mat := Mat.darkMetal, support := .wallMounted .north },
    .leaf { id := "gauge_reactor", box := AABB.mkBox (-4120) 1280 (-3890) 380 860 42
            prim := .guiGauge "CORE" 920 ⟨255, 168, 52⟩ .posZ
            mat := Mat.darkMetal, support := .attachedTo "left_panel" },
    .leaf { id := "gauge_shield", box := AABB.mkBox (-3560) 1280 (-3890) 380 860 42
            prim := .guiGauge "SHLD" 860 ⟨64, 224, 255⟩ .posZ
            mat := Mat.darkMetal, support := .attachedTo "left_panel" },
    .leaf { id := "gauge_grav", box := AABB.mkBox (-3000) 1280 (-3890) 380 860 42
            prim := .guiGauge "GRAV" 780 ⟨72, 238, 164⟩ .posZ
            mat := Mat.darkMetal, support := .attachedTo "left_panel" },
    -- Right status & alert control panel
    .leaf { id := "right_panel", box := AABB.mkBox 1880 1180 (-4000) 2480 1740 120
            prim := .guiPanel "BRIDGE STATUS CONTROL"
              ["SECURITY: FORMAL KERNEL", "AUTOPILOT: ENGAGED", "SELECT DECK MODE BELOW"]
              ⟨72, 238, 168⟩ ⟨10, 18, 28⟩ .posZ
            mat := Mat.darkMetal, support := .wallMounted .north },
    -- Lower architectural bulkhead wainscoting under screens
    .leaf { id := "north_dado", box := AABB.mkBox (-4500) 0 (-4000) 9000 1040 140
            prim := .roundedBox 12, mat := Mat.steel, support := .grounded }
  ] ++ alertButtons)

/-! ### Zone 2: Twin Interactive 3D Helm & Tactical Control Consoles -/

private def helmConsoleZone : SceneNode :=
  let topY : Int := 920
  let leftButtons : List SceneNode :=
    guiButtonGridZ "helm_l" "console_l_upper" (-2200) 1180 (-2280) 290 84 26 32 24 3 [
      ("WARP",    "deck_warp",    ⟨64, 224, 255⟩),
      ("SCAN",    "deck_scan",    ⟨72, 238, 168⟩),
      ("SHIELDS", "deck_shields", ⟨255, 184, 56⟩),
      ("ORBIT+",  "deck_orbit",   ⟨184, 118, 255⟩),
      ("DOCK",    "deck_dock",    ⟨96, 172, 255⟩),
      ("VERIFY",  "deck_verify",  ⟨255, 92, 148⟩)
    ]
  let powerCols : List SceneNode :=
    let cols : List RGB := [⟨64, 224, 255⟩, ⟨72, 238, 168⟩, ⟨255, 206, 62⟩, ⟨255, 96, 128⟩]
    let rec goCol (i : Nat) : List RGB → List SceneNode
      | [] => []
      | c :: rest =>
        let bx : Int := 560 + Int.ofNat i * 160
        .leaf {
          id := s!"power_col_{i}"
          box := AABB.mkBox bx topY (-2720) 92 420 92
          prim := .roundedBox 12
          mat := Mat.neon c.r c.g c.b 2100
          anim := .pulseY 72 (1300 + i * 280) (i * 900)
          support := .supportedBy "console_r_base"
          castShadow := false
        } :: goCol (i + 1) rest
    goCol 0 cols
  mkZone "helm_console_zone" ([
    -- Left Navigation Console Base
    .leaf { id := "console_l_base", box := AABB.mkBox (-2320) 0 (-2960) 1960 920 680
            prim := .roundedBox 18, mat := Mat.darkMetal, support := .grounded },
    .leaf { id := "console_l_upper", box := AABB.mkBox (-2260) topY (-2920) 1080 440 640
            prim := .guiPanel "HELM NAVIGATION 3D"
              ["HEADING: 042.8°  PITCH: +0.0°", "PUSHBUTTONS VERIFIED COLLISION-FREE"]
              ⟨64, 224, 255⟩ ⟨12, 20, 34⟩ .posZ
            mat := Mat.steel, support := .supportedBy "console_l_base" },
    -- Animated Throttle Lever sliding along Z in a verified track!
    .leaf { id := "throttle_track", box := AABB.mkBox (-920) topY (-2720) 220 42 360
            prim := .roundedBox 6, mat := Mat.chrome, support := .supportedBy "console_l_base" },
    .leaf { id := "throttle_handle", box := AABB.mkBox (-890) (topY + 42) (-2580) 160 184 80
            prim := .roundedBox 10, mat := Mat.neon 255 174 54 1700,
            anim := .oscillate 0 0 110 950 0,
            support := .supportedBy "throttle_track" },
    -- Right Tactical / Power Console Base
    .leaf { id := "console_r_base", box := AABB.mkBox 360 0 (-2960) 1960 920 680
            prim := .roundedBox 18, mat := Mat.darkMetal, support := .grounded },
    .leaf { id := "console_r_hud", box := AABB.mkBox 1300 topY (-2880) 920 440 360
            prim := .guiPanel "POWER MATRIX"
              ["OUTPUT: 4.82 GW", "HARMONIC PULSE ACTIVE", "ZERO INTERPENETRATION"]
              ⟨255, 184, 56⟩ ⟨14, 18, 30⟩ .posZ
            mat := Mat.steel, support := .supportedBy "console_r_base" },
    -- Glowing floor trim strips
    .leaf { id := "helm_trim_l", box := AABB.mkBox (-2240) 0 (-2280) 1800 32 48
            prim := .box, mat := Mat.neon 0 224 255 2100, support := .grounded, castShadow := false },
    .leaf { id := "helm_trim_r", box := AABB.mkBox 440 0 (-2280) 1800 32 48
            prim := .box, mat := Mat.neon 255 168 56 2100, support := .grounded, castShadow := false }
  ] ++ leftButtons ++ powerCols)

/-! ### Zone 3: Centerpiece Layered Holographic Solar Orrery (360° Verified Orbits!) -/

private def holoOrreryZone : SceneNode :=
  let cx : Int := 0
  let cz : Int := 320
  -- Planet 2: Ringed Gas Giant (kinematicGroup: planet sphere + halo ring orbiting rigidly!)
  let ringedPlanetParts : List Element := [
    { id := "gas_core", box := AABB.mkSphere (cx + 760) 1940 cz 86
      prim := .sphere 20, mat := Mat.hologram 255 148 76 1900, support := .floatingUI, castShadow := false },
    { id := "gas_ring_n", box := AABB.mkBox (cx + 620) 1930 (cz - 140) 280 20 50
      prim := .roundedBox 4, mat := Mat.hologram 255 214 112 2200, support := .floatingUI, castShadow := false },
    { id := "gas_ring_s", box := AABB.mkBox (cx + 620) 1930 (cz + 90) 280 20 50
      prim := .roundedBox 4, mat := Mat.hologram 255 214 112 2200, support := .floatingUI, castShadow := false }
  ]
  mkZone "holo_orrery_zone" [
    -- Circular Pedestal Base grounded at y = 0
    .leaf { id := "orrery_plinth", box := AABB.mkCylY cx 0 cz 1120 110
            prim := .cylinder .Y 36, mat := Mat.darkMetal, support := .grounded },
    .leaf { id := "orrery_col", box := AABB.mkCylY cx 110 cz 680 680
            prim := .cylinder .Y 32, mat := Mat.steel, support := .supportedBy "orrery_plinth" },
    .leaf { id := "orrery_deck", box := AABB.mkCylY cx 790 cz 1060 90
            prim := .cylinder .Y 36, mat := Mat.darkMetal, support := .supportedBy "orrery_col" },
    .leaf { id := "orrery_emitter", box := AABB.mkCylY cx 880 cz 820 42
            prim := .torus .Y 120, mat := Mat.neon 0 232 255 2500,
            support := .supportedBy "orrery_deck", castShadow := false },
    -- Holographic Reference Ring (Y = 980..1040)
    .leaf { id := "holo_ring_base", box := AABB.mkCylY cx 980 cz 940 50
            prim := .torus .Y 70, mat := Mat.hologram 0 220 255 1700,
            anim := .spin .Y ⟨cx, 1005, cz⟩ 400 0,
            support := .floatingUI, castShadow := false },
    -- Orbit Stratum 1 (Y = 1140..1310): Fast Inner Cyan World (orbit r = 460mm)
    .leaf { id := "planet_inner", box := AABB.mkSphere (cx + 460) 1225 cz 78
            prim := .sphere 20, mat := Mat.hologram 64 238 255 2200,
            anim := .spin .Y ⟨cx, 1225, cz⟩ 1950 0,
            support := .floatingUI, castShadow := false },
    -- Central Glowing Star (Y = 1410..1770, gently hovering ±28mm!)
    .leaf { id := "holo_sun", box := AABB.mkSphere cx 1590 cz 152
            prim := .sphere 24, mat := Mat.lampGlow 255 204 82 3200,
            anim := .oscillate 0 28 0 1100 0,
            support := .floatingUI, castShadow := false },
    -- Orbit Stratum 2 (Y = 1854..2026): Majestic Ringed Gas Giant (orbit r = 760mm)
    mkKinematic "planet_ringed" (.spin .Y ⟨cx, 1940, cz⟩ (-1050) 1200) .floatingUI ringedPlanetParts,
    -- Orbit Stratum 3 (Y = 2120..2260): Outer Violet Relay Satellite (orbit r = 980mm)
    .leaf { id := "planet_outer", box := AABB.mkSphere (cx - 980) 2190 cz 64
            prim := .sphere 18, mat := Mat.hologram 196 92 255 2300,
            anim := .spin .Y ⟨cx, 2190, cz⟩ 780 2400,
            support := .floatingUI, castShadow := false }
  ]

/-! ### Zones 4 & 5: Animated Bridge Officers Inspecting Consoles & Holographic Orrery -/

private def captainZone : SceneNode :=
  mkZone "captain_zone" [
    mkStandingCharacter "captain_axiom" (-2580) (-420) true
      styleCaptain (.scannerPad ⟨64, 224, 255⟩) 1400 200 .deg15
  ]

private def scienceOfficerZone : SceneNode :=
  mkZone "science_officer_zone" [
    mkStandingCharacter "lt_curry" 2580 560 false
      styleScienceOfficer (.scannerPad ⟨72, 238, 168⟩) 1600 1800 .deg15
  ]

/-! ### Zones 6 & 7: West & East Wall Spatial GUI Terminals -/

private def westStationZone : SceneNode :=
  mkZone "west_station_zone" [
    .leaf { id := "west_desk", box := AABB.mkBox (-5000) 0 (-1600) 640 880 2800
            prim := .roundedBox 16, mat := Mat.darkMetal, support := .grounded },
    .leaf { id := "west_hud", box := AABB.mkBox (-5000) 1140 (-1480) 90 1320 2560
            prim := .guiPanel "FORMAL VERIFICATION ENGINE"
              ["AXIOMS: propext, Quot.sound",
               "SORRY COUNT: 0",
               "COLLISIONS ACROSS ALL t: 0",
               "ORBITAL BANDS: PROVABLY DISJOINT"]
              ⟨72, 238, 168⟩ ⟨8, 18, 26⟩ .posX
            mat := Mat.darkMetal, support := .wallMounted .west },
    .leaf { id := "west_btn_1", box := AABB.mkBox (-4840) 880 (-900) 240 84 340
            prim := .guiButton "DIAGNOSTIC" "deck_diag" ⟨64, 224, 255⟩ .posY 10
            mat := Mat.steel, support := .supportedBy "west_desk" },
    .leaf { id := "west_btn_2", box := AABB.mkBox (-4840) 880 160 240 84 340
            prim := .guiButton "RECALIBRATE" "deck_calib" ⟨255, 184, 56⟩ .posY 10
            mat := Mat.steel, support := .supportedBy "west_desk" }
  ]

private def eastStationZone : SceneNode :=
  let waveBars : List SceneNode :=
    let rec goW (i : Nat) : Nat → List SceneNode
      | 0 => []
      | n + 1 =>
        let bz : Int := -960 + Int.ofNat i * 180
        .leaf {
          id := s!"comms_bar_{i}"
          box := AABB.mkBox 4440 880 bz 74 520 96
          prim := .roundedBox 10
          mat := Mat.neon 64 (160 + i * 12) 255 2100
          anim := .pulseY 60 (1500 + i * 240) (i * 650)
          support := .supportedBy "east_desk"
          castShadow := false
        } :: goW (i + 1) n
    goW 0 8
  mkZone "east_station_zone" ([
    .leaf { id := "east_desk", box := AABB.mkBox 4360 0 (-1600) 640 880 2800
            prim := .roundedBox 16, mat := Mat.darkMetal, support := .grounded },
    .leaf { id := "east_hud", box := AABB.mkBox 4910 1540 (-1480) 90 1120 2560
            prim := .guiPanel "SUBSPACE COMMS ARRAY"
              ["CARRIER: 4.19 GHz", "SIGNAL INTEGRITY: 99.8%", "BEACON: ACTIVE"]
              ⟨196, 112, 255⟩ ⟨14, 12, 28⟩ .negX
            mat := Mat.darkMetal, support := .wallMounted .east }
  ] ++ waveBars)

/-! ### Zone 8: Overhead Architectural Ribs & Spinning Holographic Sensor Halo -/

private def bridgeCeilingZone : SceneNode :=
  let sensorParts : List Element := [
    { id := "hub", box := AABB.mkCylY 0 3420 320 140 160
      prim := .cylinder .Y 24, mat := Mat.chrome, support := .floatingUI },
    { id := "arm_px", box := AABB.mkBox 140 3470 280 720 42 80
      prim := .roundedBox 8, mat := Mat.neon 0 228 255 2100, support := .floatingUI, castShadow := false },
    { id := "arm_nx", box := AABB.mkBox (-860) 3470 280 720 42 80
      prim := .roundedBox 8, mat := Mat.neon 0 228 255 2100, support := .floatingUI, castShadow := false },
    { id := "arm_pz", box := AABB.mkBox (-40) 3470 460 80 42 720
      prim := .roundedBox 8, mat := Mat.neon 255 178 58 2100, support := .floatingUI, castShadow := false },
    { id := "arm_nz", box := AABB.mkBox (-40) 3470 (-540) 80 42 720
      prim := .roundedBox 8, mat := Mat.neon 255 178 58 2100, support := .floatingUI, castShadow := false }
  ]
  mkZone "bridge_ceiling_zone" [
    .leaf { id := "sensor_mount", box := AABB.mkCylY 0 3920 320 180 80
            prim := .cylinder .Y 24, mat := Mat.darkMetal, support := .ceilingHung },
    .leaf { id := "sensor_stem", box := AABB.mkCylY 0 3580 320 36 340
            prim := .cylinder .Y 16, mat := Mat.steel, support := .attachedTo "sensor_mount" },
    mkKinematic "sensor_halo" (.spin .Y ⟨0, 3490, 320⟩ 900 0) (.attachedTo "sensor_stem") sensorParts,
    .leaf { id := "ceil_rib_n", box := AABB.mkBox (-3600) 3840 (-2500) 7200 160 220
            prim := .box, mat := Mat.neon 140 218 255 1600, support := .ceilingHung, castShadow := false },
    .leaf { id := "ceil_rib_s", box := AABB.mkBox (-3600) 3840 2400 7200 160 220
            prim := .box, mat := Mat.neon 140 218 255 1600, support := .ceilingHung, castShadow := false }
  ]

/-! ### Complete Scene & Kernel Verification Proof -/

def orbitalDeckScene : Scene := {
  id := "orbital-deck"
  title := "Orbital Command Deck"
  subtitle := "Sci-Fi Spatial 3D GUI Bridge with Layered Holographic Orrery & Animated Officers"
  room := {
    interior := deckRoomBox
    floorMat := { color := ⟨34, 40, 52⟩, roughness := 340, metalness := 620, texture := .checkerTile }
    wallMat  := { color := ⟨24, 30, 42⟩, roughness := 480, metalness := 580, texture := .brushedMetal }
    ceilingMat := { color := ⟨18, 22, 32⟩, roughness := 560, metalness := 480, texture := .brushedMetal }
    skyColor := ⟨6, 10, 18⟩
    fogColor := ⟨8, 14, 24⟩
    fogDensity := 12
    openSky := false
  }
  ambientColor := ⟨132, 168, 210⟩
  ambientIntensity := 760
  lights := [
    { id := "sun_light",   kind := .point 10000, pos := ⟨0, 1650, 320⟩,     color := ⟨255, 206, 108⟩, intensity := 4600, castShadow := true },
    { id := "screen_glow", kind := .point 11000, pos := ⟨0, 2250, -3200⟩,   color := ⟨96, 218, 255⟩,  intensity := 3600, castShadow := false },
    { id := "helm_l_glow", kind := .point 8000,  pos := ⟨-1600, 1750, -2100⟩, color := ⟨128, 224, 255⟩, intensity := 2800, castShadow := false },
    { id := "helm_r_glow", kind := .point 8000,  pos := ⟨1600, 1750, -2100⟩,  color := ⟨255, 194, 112⟩, intensity := 2800, castShadow := false },
    { id := "deck_top",    kind := .point 14000, pos := ⟨0, 3200, 2500⟩,    color := ⟨188, 216, 255⟩, intensity := 3200, castShadow := true }
  ]
  cameras := [
    { id := "hero_deck",   name := "Command Bridge Hero",  pos := ⟨2450, 2180, 3350⟩, target := ⟨-200, 1450, -1000⟩, fovDeg := 52 },
    { id := "orrery_view", name := "Holographic Orrery",   pos := ⟨-1650, 1850, 2350⟩, target := ⟨0, 1550, 320⟩,     fovDeg := 46 },
    { id := "helm_view",   name := "3D Control Consoles",  pos := ⟨0, 1680, -820⟩,    target := ⟨0, 1300, -3400⟩,    fovDeg := 56 },
    { id := "overview",    name := "Full Deck Overview",   pos := ⟨0, 2650, 3550⟩,    target := ⟨0, 1100, -700⟩,     fovDeg := 58 }
  ]
  root := mkZone "orbital_deck_root" [
    mainViewscreenZone,
    helmConsoleZone,
    holoOrreryZone,
    captainZone,
    scienceOfficerZone,
    westStationZone,
    eastStationZone,
    bridgeCeilingZone
  ]
}

set_option maxRecDepth 4096 in
theorem orbitalDeck_verified : SceneValid orbitalDeckScene :=
  checkSceneValid_sound orbitalDeckScene rfl

set_option maxRecDepth 4096 in
theorem orbitalDeck_memory_verified : AllProfilesShadersValid orbitalDeckScene :=
  checkAllProfilesShadersValid_sound orbitalDeckScene rfl

def orbitalDeckVerified : VerifiedScene :=
  { scene := orbitalDeckScene, proof := orbitalDeck_verified, memoryProof := orbitalDeck_memory_verified }

end Veri3D.Scenes
