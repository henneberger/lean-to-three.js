/-
  Veri3D.Scenes.AxiomBar
  Scene 1: "The Axiom Lounge" — Full 3D Cocktail Bar with 6 Animated Characters,
  Interactive 3D POS & Drink Menu GUI, Retro 3D Jukebox with Equalizer,
  Spinning Brass Ceiling Fan, and Backlit Liquor Wall.

  Formally verified in Lean 4's kernel (`theorem axiomBar_verified : SceneValid axiomBarScene`).
-/
import Veri3D.Core
import Veri3D.DSL
import Veri3D.Verify
import Veri3D.Components

namespace Veri3D.Scenes

open Veri3D Veri3D.Components

private def barRoomBox : AABB := AABB.mkBox (-5000) 0 (-3800) 10000 3800 7600

/-! ### Character Palettes -/

private def styleBartender : CharStyle := {
  skin   := Mat.skin 232 186 154
  hair   := Mat.solid 44 30 22 720 40
  shirt  := Mat.fabric 240 238 232
  pants  := Mat.fabric 34 36 44
  shoes  := Mat.leatherBlack
  accent := Mat.fabric 146 28 38
}

private def stylePatron1 : CharStyle := {
  skin   := Mat.skin 198 144 108
  hair   := Mat.solid 28 22 20 750 30
  shirt  := Mat.fabric 38 118 132
  pants  := Mat.fabric 46 50 62
  shoes  := Mat.leatherBrown
  accent := Mat.brass
}

private def stylePatron2 : CharStyle := {
  skin   := Mat.skin 242 202 174
  hair   := Mat.solid 144 62 34 650 50
  shirt  := Mat.fabric 138 48 92
  pants  := Mat.fabric 36 36 46
  shoes  := Mat.leatherBlack
  accent := Mat.brass
}

private def styleBoothAlpha : CharStyle := {
  skin   := Mat.skin 142 96 68
  hair   := Mat.solid 24 20 18 800 20
  shirt  := Mat.fabric 42 64 118
  pants  := Mat.fabric 54 52 50
  shoes  := Mat.leatherBrown
  accent := Mat.brass
}

private def styleBoothBeta : CharStyle := {
  skin   := Mat.skin 236 194 162
  hair   := Mat.solid 204 162 84 620 60
  shirt  := Mat.fabric 42 126 88
  pants  := Mat.fabric 42 44 52
  shoes  := Mat.leatherBlack
  accent := Mat.leatherRed
}

private def styleDancer : CharStyle := {
  skin   := Mat.skin 216 164 128
  hair   := Mat.solid 36 28 32 700 40
  shirt  := Mat.fabric 212 152 44
  pants  := Mat.fabric 32 34 46
  shoes  := Mat.solid 226 226 232 450 80
  accent := Mat.neon 0 230 255 1200
}

/-! ### Zone 1: Back Bar Cabinet, Illuminated Bottle Shelves, Neon Sign & 3D Drink Menu -/

private def backBarZone : SceneNode :=
  let shelf1Y : Int := 920
  let shelf2Y : Int := 1420
  let shelf3Y : Int := 1880
  let bottleColors1 : List RGB := [
    ⟨218, 128, 32⟩, ⟨46, 178, 92⟩, ⟨208, 42, 54⟩, ⟨74, 152, 232⟩,
    ⟨232, 176, 48⟩, ⟨164, 62, 206⟩, ⟨224, 96, 42⟩
  ]
  let bottleColors2 : List RGB := [
    ⟨64, 204, 192⟩, ⟨228, 158, 44⟩, ⟨194, 38, 86⟩, ⟨84, 196, 78⟩,
    ⟨212, 110, 38⟩, ⟨112, 92, 224⟩
  ]
  let row1Bottles : List SceneNode :=
    layoutRowX (-3260) 320 bottleColors1 fun i x col =>
      mkLiquorBottle s!"bot1_{i}" x (shelf1Y + 24) (-3540) (170 + Int.ofNat ((i % 3) * 28))
        col (if i % 2 = 0 then Mat.brass else Mat.chrome) (.supportedBy "shelf_1")
  let row2Bottles : List SceneNode :=
    layoutRowX (-3100) 340 bottleColors2 fun i x col =>
      mkLiquorBottle s!"bot2_{i}" x (shelf2Y + 24) (-3560) (165 + Int.ofNat ((i % 2) * 32))
        col (if i % 2 = 1 then Mat.brass else Mat.chrome) (.supportedBy "shelf_2")
  let menuButtons : List SceneNode :=
    guiButtonGridZ "menu" "menu_board" 1260 1840 (-3710) 440 150 28 36 36 2 [
      ("OLD FASHIONED", "order_old_fashioned", ⟨245, 168, 52⟩),
      ("LAMBDA MARTINI", "order_martini",      ⟨72, 224, 210⟩),
      ("QED NEGRONI",    "order_negroni",      ⟨238, 68, 82⟩),
      ("AXIOM FIZZ",     "order_fizz",         ⟨182, 118, 255⟩)
    ]
  mkZone "back_bar_zone" ([
    -- Lower mahogany cabinet flush on floor & north wall
    .leaf { id := "cabinet_base", box := AABB.mkBox (-3500) 0 (-3800) 5800 920 520
            prim := .roundedBox 12, mat := Mat.mahogany, support := .grounded },
    -- Shelf 1 plank resting on cabinet
    .leaf { id := "shelf_1", box := AABB.mkBox (-3480) shelf1Y (-3740) 4440 24 380
            prim := .box, mat := Mat.walnut, support := .supportedBy "cabinet_base" },
    -- Backlit amber LED strip behind bottle shelf 1
    .leaf { id := "led_1", box := AABB.mkBox (-3440) (shelf1Y + 24) (-3800) 4360 36 24
            prim := .box, mat := Mat.neon 255 184 82 2200, support := .wallMounted .north, castShadow := false },
    -- Shelf 2 plank mounted on north wall
    .leaf { id := "shelf_2", box := AABB.mkBox (-3480) shelf2Y (-3800) 4440 24 380
            prim := .box, mat := Mat.walnut, support := .wallMounted .north },
    -- Backlit cyan-gold LED strip behind shelf 2
    .leaf { id := "led_2", box := AABB.mkBox (-3440) (shelf2Y + 24) (-3800) 4360 36 24
            prim := .box, mat := Mat.neon 255 160 64 2000, support := .wallMounted .north, castShadow := false },
    -- Top decorative cornice shelf
    .leaf { id := "shelf_3", box := AABB.mkBox (-3480) shelf3Y (-3800) 4440 34 380
            prim := .box, mat := Mat.mahogany, support := .wallMounted .north },
    -- Back-bar ornamental brass-framed mirror panel above top shelf
    .leaf { id := "mirror_frame", box := AABB.mkBox (-3420) 1934 (-3800) 1720 620 42
            prim := .guiPanel "SPIRITS ARCHIVE"
              ["SINGLE MALT  18YR", "BOTANICAL GIN", "AGED BOURBON", "VERIFIED ZERO-CLIP"]
              ⟨245, 196, 98⟩ ⟨26, 20, 18⟩ .posZ
            mat := Mat.brass, support := .wallMounted .north },
    -- Glowing signature neon sign "AXIOM LOUNGE"
    .leaf { id := "neon_main", box := AABB.mkBox (-1600) 2620 (-3800) 2900 580 56
            prim := .guiSign "THE AXIOM LOUNGE" "PROVABLY COLLISION-FREE COCKTAILS" ⟨255, 168, 56⟩ .posZ
            mat := Mat.darkMetal, support := .wallMounted .north, castShadow := false },
    -- Glowing cocktail icon / proof badge beside neon sign
    .leaf { id := "neon_badge", box := AABB.mkBox (-3420) 2660 (-3800) 1680 500 52
            prim := .guiSign "LEAN 4 VERIFIED" "0 COLLISIONS · 0 Z-FIGHT" ⟨64, 232, 245⟩ .posZ
            mat := Mat.darkMetal, support := .wallMounted .north, castShadow := false },
    -- Interactive 3D Back-Bar Cocktail Menu Board (east side of back wall)
    .leaf { id := "menu_board", box := AABB.mkBox 1160 1120 (-3800) 1140 1480 90
            prim := .guiPanel "COCKTAIL MENU"
              ["TAP ANY DRINK BELOW", "TO SEND ORDER TO BAR"]
              ⟨255, 188, 72⟩ ⟨22, 18, 28⟩ .posZ
            mat := Mat.darkMetal, support := .wallMounted .north }
  ] ++ row1Bottles ++ row2Bottles ++ menuButtons)

/-! ### Zone 2: Animated Bartender "Lemma" Shaking Cocktails Behind the Bar -/

private def bartenderZone : SceneNode :=
  mkZone "bartender_zone" [
    mkStandingCharacter "bartender_lemma" (-450) (-2480) true
      styleBartender .cocktailShaker 2400 0 .deg20
  ]

/-! ### Zone 3: Grand Mahogany & Marble Bar Counter, Brass Taps, Drinks & 3D POS Kiosk -/

private def barCounterZone : SceneNode :=
  let topY : Int := 1080
  let posButtons : List SceneNode :=
    guiButtonGridZ "pos" "pos_frame" 1260 1320 (-1130) 200 72 24 26 22 3 [
      ("POUR",   "bar_pour",   ⟨255, 182, 58⟩),
      ("TOAST",  "bar_toast",  ⟨72, 228, 212⟩),
      ("NEON",   "bar_neon",   ⟨245, 76, 152⟩)
    ]
  mkZone "bar_counter_zone" ([
    -- Mahogany main bar body (grounded)
    .leaf { id := "bar_body", box := AABB.mkBox (-3420) 0 (-1680) 5640 1020 620
            prim := .roundedBox 16, mat := Mat.mahogany, support := .grounded },
    -- Decorative front wood panels & brass pilasters
    .leaf { id := "pilaster_1", box := AABB.mkBox (-3380) 40 (-1060) 90 940 34
            prim := .roundedBox 8, mat := Mat.walnut, support := .attachedTo "bar_body" },
    .leaf { id := "pilaster_2", box := AABB.mkBox (-1680) 40 (-1060) 90 940 34
            prim := .roundedBox 8, mat := Mat.walnut, support := .attachedTo "bar_body" },
    .leaf { id := "pilaster_3", box := AABB.mkBox 120 40 (-1060) 90 940 34
            prim := .roundedBox 8, mat := Mat.walnut, support := .attachedTo "bar_body" },
    .leaf { id := "pilaster_4", box := AABB.mkBox 2080 40 (-1060) 90 940 34
            prim := .roundedBox 8, mat := Mat.walnut, support := .attachedTo "bar_body" },
    -- Warm under-bar LED accent strip
    .leaf { id := "under_glow", box := AABB.mkBox (-3260) 990 (-1060) 5320 26 24
            prim := .box, mat := Mat.neon 255 178 72 2200, support := .attachedTo "bar_body", castShadow := false },
    -- Brass footrail brackets (grounded) + full-length brass footrail
    .leaf { id := "rail_post_1", box := AABB.mkCylY (-3100) 0 (-960) 18 168
            prim := .cylinder .Y 14, mat := Mat.brass, support := .grounded },
    .leaf { id := "rail_post_2", box := AABB.mkCylY (-1400) 0 (-960) 18 168
            prim := .cylinder .Y 14, mat := Mat.brass, support := .grounded },
    .leaf { id := "rail_post_3", box := AABB.mkCylY 400 0 (-960) 18 168
            prim := .cylinder .Y 14, mat := Mat.brass, support := .grounded },
    .leaf { id := "rail_post_4", box := AABB.mkCylY 1920 0 (-960) 18 168
            prim := .cylinder .Y 14, mat := Mat.brass, support := .grounded },
    .leaf { id := "footrail_bar", box := AABB.mkBox (-3220) 168 (-980) 5260 36 40
            prim := .cylinder .X 18, mat := Mat.brass, support := .attachedTo "rail_post_1" },
    -- Polished white marble countertop resting flush on bar_body
    .leaf { id := "bar_top", box := AABB.mkBox (-3480) 1020 (-1740) 5760 60 760
            prim := .roundedBox 10, mat := Mat.marbleWhite, support := .supportedBy "bar_body" },
    -- Brass Draft Beer Tap Tower (3 faucets)
    .leaf { id := "tap_tray", box := AABB.mkBox (-2060) topY (-1520) 560 18 220
            prim := .roundedBox 4, mat := Mat.chrome, support := .supportedBy "bar_top" },
    .leaf { id := "tap_col_l", box := AABB.mkCylY (-1940) (topY + 18) (-1440) 34 320
            prim := .cylinder .Y 20, mat := Mat.brass, support := .supportedBy "tap_tray" },
    .leaf { id := "tap_col_r", box := AABB.mkCylY (-1620) (topY + 18) (-1440) 34 320
            prim := .cylinder .Y 20, mat := Mat.brass, support := .supportedBy "tap_tray" },
    .leaf { id := "tap_bridge", box := AABB.mkBox (-2000) (topY + 338) (-1480) 440 64 80
            prim := .roundedBox 12, mat := Mat.brass, support := .attachedTo "tap_col_l" },
    .leaf { id := "tap_handle_1", box := AABB.mkCylY (-1910) (topY + 402) (-1440) 20 140
            prim := .cylinder .Y 16, mat := Mat.leatherRed, support := .supportedBy "tap_bridge" },
    .leaf { id := "tap_handle_2", box := AABB.mkCylY (-1780) (topY + 402) (-1440) 20 154
            prim := .cylinder .Y 16, mat := Mat.walnut, support := .supportedBy "tap_bridge" },
    .leaf { id := "tap_handle_3", box := AABB.mkCylY (-1650) (topY + 402) (-1440) 20 140
            prim := .cylinder .Y 16, mat := Mat.solid 40 144 96 400 100, support := .supportedBy "tap_bridge" },
    -- Warm tabletop brass bar lamp (west end of bar top)
    .leaf { id := "lamp_base", box := AABB.mkCylY (-3160) topY (-1360) 76 24
            prim := .cylinder .Y 20, mat := Mat.brass, support := .supportedBy "bar_top" },
    .leaf { id := "lamp_stem", box := AABB.mkCylY (-3160) (topY + 24) (-1360) 16 250
            prim := .cylinder .Y 14, mat := Mat.brass, support := .supportedBy "lamp_base" },
    .leaf { id := "lamp_shade", box := AABB.mkCylY (-3160) (topY + 274) (-1360) 128 134
            prim := .cone .Y false 22, mat := Mat.lampGlow 255 206 122 2200,
            support := .supportedBy "lamp_stem", castShadow := false },
    -- Served Cocktails arranged cleanly along the marble bar top
    mkMartiniGlass "drink_1" (-2450) topY (-1240) ⟨255, 174, 48⟩ (.supportedBy "bar_top"),
    mkMartiniGlass "drink_2" (-1080) topY (-1220) ⟨62, 224, 198⟩ (.supportedBy "bar_top"),
    mkMartiniGlass "drink_3" (-380)  topY (-1340) ⟨242, 68, 86⟩  (.supportedBy "bar_top"),
    mkMartiniGlass "drink_4" 260     topY (-1220) ⟨184, 110, 255⟩ (.supportedBy "bar_top"),
    -- Interactive 3D Countertop POS Kiosk (east end of bar top)
    .leaf { id := "pos_stand", box := AABB.mkBox 1380 topY (-1380) 420 96 180
            prim := .roundedBox 10, mat := Mat.darkMetal, support := .supportedBy "bar_top" },
    .leaf { id := "pos_frame", box := AABB.mkBox 1210 (topY + 96) (-1430) 760 440 300
            prim := .guiPanel "AXIOM 3D POS"
              ["ACTIVE ORDER: LAMBDA MARTINI", "PATRONS: 5  |  CLIPS: 0", "TAP BUTTONS TO INTERACT"]
              ⟨64, 232, 245⟩ ⟨16, 22, 34⟩ .posZ
            mat := Mat.darkMetal, support := .supportedBy "pos_stand" },
    .leaf { id := "pos_gauge", box := AABB.mkBox 1970 (topY + 96) (-1390) 140 380 120
            prim := .guiGauge "VIBE" 860 ⟨255, 184, 62⟩ .posZ
            mat := Mat.darkMetal, support := .attachedTo "pos_frame" }
  ] ++ posButtons)

/-! ### Zone 4: Bar Stools & Seated Animated Patrons Toasting at the Bar -/

private def stoolsAndPatronsZone : SceneNode :=
  mkZone "stools_and_patrons_zone" [
    mkBarStool "stool_1" (-2450) (-220) Mat.leatherRed,
    mkSeatedPatronOnStool "patron_theorem" (-1100) (-220)
      stylePatron1 ⟨255, 184, 52⟩ Mat.leatherRed 1450 0,
    mkSeatedPatronOnStool "patron_corollary" 250 (-220)
      stylePatron2 ⟨242, 64, 92⟩ Mat.leatherRed 1600 1800,
    mkBarStool "stool_4" 1550 (-220) Mat.leatherRed
  ]

/-! ### Zone 5: Cozy Red-Leather Lounge Booth with Two Animated Guests & Candlelit Table -/

private def loungeBoothZone : SceneNode :=
  let tableY : Int := 760
  mkZone "lounge_booth_zone" [
    -- North red-leather booth bench + Animated Guest "Alpha" facing +Z
    mkBoothBenchWithGuest "booth_north_alpha" (-3200) 980 true Mat.leatherRed styleBoothAlpha 1350 400,
    -- South red-leather booth bench + Animated Guest "Beta" facing -Z
    mkBoothBenchWithGuest "booth_south_beta" (-3200) 3020 false Mat.leatherRed styleBoothBeta 1500 2200,
    -- Walnut & Brass Lounge Table between benches (z = +1940..+2580)
    .leaf { id := "table_foot", box := AABB.mkCylY (-3200) 0 2260 240 28
            prim := .cylinder .Y 24, mat := Mat.brass, support := .grounded },
    .leaf { id := "table_post", box := AABB.mkCylY (-3200) 28 2260 48 684
            prim := .cylinder .Y 18, mat := Mat.brass, support := .supportedBy "table_foot" },
    .leaf { id := "table_top", box := AABB.mkBox (-4020) 712 1940 1640 48 640
            prim := .roundedBox 14, mat := Mat.walnut, support := .supportedBy "table_post" },
    -- Tabletop warm lantern + two drinks + interactive 3D call-server button
    .leaf { id := "candle_base", box := AABB.mkCylY (-3200) tableY 2260 56 26
            prim := .cylinder .Y 18, mat := Mat.brass, support := .supportedBy "table_top" },
    .leaf { id := "candle_glow", box := AABB.mkCylY (-3200) (tableY + 26) 2260 44 128
            prim := .cylinder .Y 18, mat := Mat.lampGlow 255 186 92 2600,
            support := .supportedBy "candle_base", castShadow := false },
    mkMartiniGlass "booth_drink_n" (-3560) tableY 2100 ⟨255, 168, 52⟩ (.supportedBy "table_top"),
    mkMartiniGlass "booth_drink_s" (-2840) tableY 2420 ⟨72, 232, 184⟩ (.supportedBy "table_top"),
    .leaf { id := "booth_call_btn", box := AABB.mkBox (-2720) tableY 2180 220 56 160
            prim := .guiButton "SERVICE" "booth_service" ⟨255, 186, 62⟩ .posY 10
            mat := Mat.darkMetal, support := .supportedBy "table_top" }
  ]

/-! ### Zone 6: Retro-Modern Illuminated 3D Jukebox with Equalizer + Animated Dancer -/

private def jukeboxAndDancerZone : SceneNode :=
  let eqColors : List RGB := [
    ⟨255, 64, 128⟩, ⟨255, 128, 48⟩, ⟨255, 212, 52⟩, ⟨68, 236, 128⟩,
    ⟨48, 224, 245⟩, ⟨96, 132, 255⟩, ⟨186, 86, 255⟩, ⟨255, 76, 196⟩
  ]
  let eqBars : List SceneNode :=
    let rec goEq (i : Nat) : List RGB → List SceneNode
      | [] => []
      | col :: rest =>
        let bz : Int := -490 + Int.ofNat i * 110
        let bar : Element := {
          id := s!"eq_bar_{i}"
          box := AABB.mkBox 4260 980 bz 48 420 68
          prim := .roundedBox 8
          mat := Mat.neon col.r col.g col.b 2300
          anim := .pulseY 64 (1600 + i * 260) (i * 750)
          support := .attachedTo "juke_body"
          castShadow := false
        }
        .leaf bar :: goEq (i + 1) rest
    goEq 0 eqColors
  let trackSpecs : List (String × String × RGB) := [
    ("JAZZ",  "track_jazz",  ⟨255, 184, 58⟩),
    ("SYNTH", "track_synth", ⟨64, 232, 255⟩),
    ("SWING", "track_swing", ⟨255, 86, 148⟩),
    ("LO-FI", "track_lofi",  ⟨144, 242, 112⟩)
  ]
  let trackButtons : List SceneNode :=
    let rec goBtn (i : Nat) : List (String × String × RGB) → List SceneNode
      | [] => []
      | (lbl, act, col) :: rest =>
        let bz : Int := -450 + Int.ofNat i * 230
        .leaf {
          id := s!"juke_btn_{i}"
          box := AABB.mkBox 4254 690 bz 54 140 180
          prim := .guiButton lbl act col .negX 10
          mat := Mat.darkMetal
          support := .attachedTo "juke_body"
        } :: goBtn (i + 1) rest
    goBtn 0 trackSpecs
  mkZone "jukebox_dance_zone" ([
    -- Main Jukebox Cabinet flush on floor & East wall (x = 4308..5000)
    .leaf { id := "juke_body", box := AABB.mkBox 4308 0 (-660) 692 1780 1200
            prim := .roundedBox 24, mat := Mat.mahogany, support := .grounded },
    -- Glowing Jukebox top arch header
    .leaf { id := "juke_crown", box := AABB.mkBox 4340 1780 (-580) 620 340 1040
            prim := .guiSign "JUKEBOX 3D" "TAP A TRACK" ⟨255, 82, 196⟩ .negX
            mat := Mat.chrome, support := .supportedBy "juke_body", castShadow := false },
    -- Neon side arch tubes (north & south faces of jukebox front)
    .leaf { id := "juke_neon_n", box := AABB.mkBox 4260 120 (-650) 48 1580 56
            prim := .capsule .Y, mat := Mat.neon 0 236 255 2400,
            support := .attachedTo "juke_body", castShadow := false },
    .leaf { id := "juke_neon_s", box := AABB.mkBox 4260 120 474 48 1580 56
            prim := .capsule .Y, mat := Mat.neon 255 72 196 2400,
            support := .attachedTo "juke_body", castShadow := false },
    -- Lower speaker grille panel
    .leaf { id := "juke_speaker", box := AABB.mkBox 4268 130 (-480) 40 480 840
            prim := .guiPanel "ACOUSTIC ENGINE"
              ["NOW PLAYING: AXIOM SWING", "BPM: 124  |  EQ VERIFIED"]
              ⟨255, 186, 68⟩ ⟨26, 18, 34⟩ .negX
            mat := Mat.brass, support := .attachedTo "juke_body" },
    -- Animated Standing Dancer / Patron "Sigma" grooving beside the Jukebox!
    mkStandingCharacter "dancer_sigma" 3480 1420 false
      styleDancer (.cocktailGlass ⟨64, 236, 255⟩) 2300 900 .deg25
  ] ++ eqBars ++ trackButtons)

/-! ### Zone 7: West Wall Neon Signage & Proof Telemetry Panel -/

private def westWallZone : SceneNode :=
  mkZone "west_wall_decor_zone" [
    .leaf { id := "west_proof_panel", box := AABB.mkBox (-5000) 1380 (-2200) 72 1120 1480
            prim := .guiPanel "VERI3D PROOF MONITOR"
              ["KERNEL: LEAN 4.19.0", "COLLISIONS: 0 (PROVEN)", "Z-FIGHTING: 0 (PROVEN)", "SWEPT BOUNDS: EXACT INT"]
              ⟨64, 238, 178⟩ ⟨14, 22, 30⟩ .posX
            mat := Mat.darkMetal, support := .wallMounted .west },
    .leaf { id := "west_neon_sign", box := AABB.mkBox (-5000) 1680 (-420) 64 560 1100
            prim := .guiSign "COCKTAILS" "OPEN LATE" ⟨255, 78, 152⟩ .posX
            mat := Mat.darkMetal, support := .wallMounted .west, castShadow := false }
  ]

/-! ### Zone 8: Ceiling Fixtures — Warm Pendant Lamps & Rigidly Spinning 4-Blade Fan -/

private def ceilingFixturesZone : SceneNode :=
  mkZone "ceiling_fixtures_zone" [
    mkPendantLamp "pendant_bar_1" (-2200) 3800 (-1350) 760 Mat.brass ⟨255, 212, 138⟩,
    mkPendantLamp "pendant_bar_2" (-550)  3800 (-1350) 760 Mat.brass ⟨255, 212, 138⟩,
    mkPendantLamp "pendant_bar_3" 1100    3800 (-1350) 760 Mat.brass ⟨255, 212, 138⟩,
    mkPendantLamp "pendant_booth" (-3200) 3800 2260    780 Mat.leatherRed ⟨255, 198, 128⟩,
    mkCeilingFan  "ceiling_fan_1" 700     3800 1550    560 1500
  ]

/-! ### Complete Scene Assembly & Formal Proof -/

def axiomBarScene : Scene := {
  id := "axiom-bar"
  title := "The Axiom Lounge"
  subtitle := "Formally Verified 3D Cocktail Bar with 6 Animated Characters & Spatial 3D GUI"
  room := {
    interior := barRoomBox
    floorMat := { color := ⟨86, 56, 38⟩, roughness := 440, metalness := 50, texture := .woodFloor }
    wallMat  := { color := ⟨42, 26, 22⟩, roughness := 740, metalness := 20, texture := .woodDark }
    ceilingMat := { color := ⟨26, 18, 18⟩, roughness := 840, metalness := 20, texture := .woodDark }
    skyColor := ⟨12, 8, 12⟩
    fogColor := ⟨16, 10, 14⟩
    fogDensity := 16
    openSky := false
  }
  ambientColor := ⟨146, 124, 118⟩
  ambientIntensity := 420
  lights := [
    { id := "bar_key_1", kind := .point 9000, pos := ⟨-2200, 2650, -1350⟩, color := ⟨255, 198, 128⟩, intensity := 2900, castShadow := false },
    { id := "bar_key_2", kind := .point 9000, pos := ⟨-550, 2650, -1350⟩,  color := ⟨255, 196, 124⟩, intensity := 3200, castShadow := true },
    { id := "bar_key_3", kind := .point 9000, pos := ⟨1100, 2650, -1350⟩,  color := ⟨255, 202, 134⟩, intensity := 2800, castShadow := false },
    { id := "booth_warm", kind := .point 7500, pos := ⟨-3200, 2550, 2260⟩, color := ⟨255, 178, 108⟩, intensity := 2800, castShadow := true },
    { id := "juke_neon", kind := .point 8000, pos := ⟨3600, 1950, 150⟩,    color := ⟨118, 196, 255⟩, intensity := 2600, castShadow := false },
    { id := "back_glow", kind := .point 8000, pos := ⟨-500, 2200, -3200⟩,  color := ⟨255, 168, 86⟩,  intensity := 2400, castShadow := false },
    { id := "room_fill", kind := .point 13000, pos := ⟨400, 2900, 2600⟩,   color := ⟨186, 172, 208⟩, intensity := 1500, castShadow := false }
  ]
  cameras := [
    { id := "hero_bar",       name := "Hero Lounge View",   pos := ⟨2050, 1980, 3150⟩, target := ⟨-800, 1150, -1650⟩, fovDeg := 52 },
    { id := "bar_closeup",    name := "Bartender & Patrons", pos := ⟨-350, 1680, 1180⟩, target := ⟨-450, 1240, -2350⟩, fovDeg := 48 },
    { id := "booth_view",     name := "Candlelit Booth",     pos := ⟨-600, 1680, 2260⟩, target := ⟨-3200, 1020, 2260⟩, fovDeg := 48 },
    { id := "jukebox_view",   name := "Jukebox & Dancer",    pos := ⟨1280, 1620, 1650⟩, target := ⟨4400, 1150, 260⟩,   fovDeg := 50 },
    { id := "overview_bar",   name := "Room Overview",       pos := ⟨0, 2480, 3450⟩,    target := ⟨-200, 950, -900⟩,   fovDeg := 58 }
  ]
  root := mkZone "axiom_bar_root" [
    backBarZone,
    bartenderZone,
    barCounterZone,
    stoolsAndPatronsZone,
    loungeBoothZone,
    jukeboxAndDancerZone,
    westWallZone,
    ceilingFixturesZone
  ]
}

set_option maxRecDepth 4096 in
/-- MACHINE-CHECKED LEAN 4 PROOF: `axiomBarScene` has ZERO collisions, ZERO clipping,
    ZERO Z-fighting, ZERO unintended floating objects, and verified camera & animation envelopes! -/
theorem axiomBar_verified : SceneValid axiomBarScene :=
  checkSceneValid_sound axiomBarScene rfl

set_option maxRecDepth 4096 in
/-- MACHINE-CHECKED LEAN 4 GPU MEMORY & SHADER PROOF: `axiomBarScene` fits strictly within
    ALL 4 hardware VRAM profiles (16 MB / 48 MB / 128 MB / 256 MB) across ALL 5 verified shaders! -/
theorem axiomBar_memory_verified : AllProfilesShadersValid axiomBarScene :=
  checkAllProfilesShadersValid_sound axiomBarScene rfl

def axiomBarVerified : VerifiedScene :=
  { scene := axiomBarScene, proof := axiomBar_verified, memoryProof := axiomBar_memory_verified }

end Veri3D.Scenes
