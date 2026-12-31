import Veri3D
open Veri3D

def tabletop : SceneNode :=
  .leaf { id := "table_top", box := AABB.mkBox (-4020) 712 1940 1640 48 640
          prim := .roundedBox 14, mat := Mat.walnut, support := .supportedBy "table_post" }

def serviceButton : SceneNode :=
  .leaf { id := "booth_call_btn", box := AABB.mkBox (-2720) 760 2180 220 56 160
          prim := .guiButton "SERVICE" "booth_service" ⟨255, 186, 62⟩ .posY 10
          mat := Mat.darkMetal, support := .supportedBy "table_top" }

theorem button_fits :
    serviceButton.envelope.supportedOn tabletop.envelope ∧
    serviceButton.envelope.disjointInterior tabletop.envelope := by
  constructor
  · exact AABB.checkSupportedOn_sound rfl
  · exact AABB.checkDisjoint_sound rfl
