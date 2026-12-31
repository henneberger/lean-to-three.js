import Veri3D.Navigation
import Veri3D.Scenes.AxiomBar

namespace Veri3D.Scenes.BarNavigation

private def children : SceneNode → List SceneNode
  | .zone _ _ cs => cs
  | _ => []

private def zones := children axiomBarScene.root

private def bartender := (zones.filter (·.id == "bartender_zone")).flatMap flattenRigidBodies

/-- Recenter the actual bartender's swept parts. Widen shoes and legs
    for the walking gait, including both extremes of each stride. -/
private def walkingPart (part : String × AABB) : AABB :=
  let b := part.2.translate 450 0 2480
  if part.1 == "shoe_l" || part.1 == "shoe_r" then
    { b with minZ := -298, maxZ := 298, maxY := 145 }
  else if part.1 == "leg_l" || part.1 == "leg_r" then
    { b with minZ := -237, maxZ := 237, minY := 0, maxY := 821 }
  else b

def parts := bartender.map walkingPart

def obstacles := ((zones.filter (·.id != "bartender_zone")).flatMap flattenRigidBodies).map Prod.snd

/-- Face the pink patron and walk from z = 1 m to z = 320 mm. -/
def approach : Motion := ⟨⟨250,250⟩, ⟨320,1000⟩, ⟨-1000,-1000⟩, ⟨0,0⟩⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem loaded : parts.length = 12 ∧ obstacles.length = 189 := ⟨rfl, rfl⟩

theorem approach_accepted :
    approach.accepts axiomBarScene.room.interior parts obstacles = true := rfl

theorem closer_rejected :
    ({ approach with z := ⟨240,1000⟩ } : Motion).accepts
      axiomBarScene.room.interior parts obstacles = false := rfl

theorem approach_safe (z : Int) (hz : 320 ≤ z ∧ z ≤ 1000)
    {b : AABB} (hb : b ∈ parts) {p : Vec3} (hp : b.containsPt p) :
    axiomBarScene.room.interior.atScale.containsPt (yawPoint 250 z (-1000) 0 p) ∧
    ∀ o ∈ obstacles, ¬ o.atScale.containsOpenPt (yawPoint 250 z (-1000) 0 p) :=
  Motion.accepts_sound approach_accepted ⟨Int.le_refl _, Int.le_refl _⟩ hz
    ⟨Int.le_refl _, Int.le_refl _⟩ ⟨Int.le_refl _, Int.le_refl _⟩ hb hp

/-- Sliding sideways at the accepted distance also clears the scene. -/
theorem slide_accepted :
    ({ approach with x := ⟨150,350⟩, z := ⟨320,320⟩ } : Motion).accepts
      axiomBarScene.room.interior parts obstacles = true := rfl

/-- At the same location turning the arms broadside to the patron is unsafe. -/
theorem broadside_rejected :
    (⟨⟨250,250⟩, ⟨320,320⟩, ⟨0,0⟩, ⟨1000,1000⟩⟩ : Motion).accepts
      axiomBarScene.room.interior parts obstacles = false := rfl

end Veri3D.Scenes.BarNavigation
