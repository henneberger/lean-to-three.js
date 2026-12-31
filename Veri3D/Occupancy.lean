import Veri3D.Verify

namespace Veri3D

local instance (b : AABB) (p : Vec3) : Decidable (b.containsOpenPt p) := by
  unfold AABB.containsOpenPt
  infer_instance

/-- Count entries, even when two bodies happen to have the same name. -/
def occupancy (p : Vec3) : List (String × AABB) → Nat
  | [] => 0
  | b :: bs => if b.2.containsOpenPt p then 1 + occupancy p bs else occupancy p bs

private theorem empty_at (p : Vec3) (bs : List (String × AABB))
    (h : ∀ b ∈ bs, ¬ b.2.containsOpenPt p) : occupancy p bs = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.forall_mem_cons] at h
    simp [occupancy, h.1, ih h.2]

theorem occupancy_le_one (p : Vec3) (bs : List (String × AABB))
    (h : ListPairwise (fun a b => a.2.disjointInterior b.2) bs) :
    occupancy p bs ≤ 1 := by
  induction bs with
  | nil => simp [occupancy]
  | cons a rest ih =>
    change (∀ b ∈ rest, a.2.disjointInterior b.2) ∧ _ at h
    by_cases ha : a.2.containsOpenPt p
    · have hz : occupancy p rest = 0 := by
        apply empty_at
        intro b hb inside
        exact AABB.disjointInterior_no_shared_interior_point
          (h.1 b hb) p ⟨ha, inside⟩
      simp [occupancy, ha, hz]
    · simpa [occupancy, ha] using ih h.2

theorem VerifiedScene.unique_occupancy (v : VerifiedScene) (p : Vec3) :
    occupancy p (flattenRigidBodies v.scene.root) ≤ 1 :=
  occupancy_le_one p _ v.proof.global_no_collisions

end Veri3D
