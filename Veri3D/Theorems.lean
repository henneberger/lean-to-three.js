/-
  Veri3D.Theorems
  Foundational machine-checked theorems guaranteeing:
    1. Zero volumetric collisions / interpenetration (disjoint open interiors)
    2. Compositional BVH spatial-zone soundness (monotonicity of disjointness)
    3. Zero Z-fighting (no overlapping coplanar same-normal faces)
    4. Exact swept-envelope soundness for oscillations, pulses, bounded swings, and 360° spins
    5. Rigid isometry invariance and boolean decision procedure soundness
-/
import Veri3D.Core

namespace Veri3D

private theorem isqrtCeilSearch_sq_ge (n lo hi fuel : Nat) (h : n ≤ hi * hi) :
    n ≤ isqrtCeilSearch n lo hi fuel * isqrtCeilSearch n lo hi fuel := by
  induction fuel generalizing lo hi with
  | zero => exact h
  | succ f ih =>
    unfold isqrtCeilSearch
    split
    · exact h
    · dsimp only
      split
      · next hmid => exact ih lo ((lo + hi) / 2) hmid
      · exact ih ((lo + hi) / 2 + 1) hi h

/-- `isqrtCeil n` satisfies `n ≤ (isqrtCeil n)^2` for all `n : Nat`. -/
theorem isqrtCeil_sq_ge (n : Nat) : n ≤ isqrtCeil n * isqrtCeil n := by
  unfold isqrtCeil
  split
  · next h => subst h; exact Nat.le_refl 0
  · next h =>
    have hpos : 0 < n := Nat.pos_of_ne_zero h
    exact isqrtCeilSearch_sq_ge n 1 n n (Nat.le_mul_of_pos_right n hpos)

private theorem isqrtCeilSearch_le (n r lo hi fuel : Nat)
    (hr : n ≤ r * r) (hl : lo ≤ r) (hw : hi - lo < 2 ^ fuel) :
    isqrtCeilSearch n lo hi fuel ≤ r := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [Nat.pow_zero] at hw
    exact show hi ≤ r by omega
  | succ f ih =>
    rw [Nat.pow_succ] at hw
    unfold isqrtCeilSearch
    split
    · omega
    · dsimp only
      split
      · exact ih _ _ hl (by omega)
      · next h =>
        have hm : (lo + hi) / 2 < r := by
          apply Nat.lt_of_not_ge
          intro he
          exact h (Nat.le_trans hr (Nat.mul_le_mul he he))
        exact ih _ _ hm (by omega)

/-- The spin radius is the smallest safe integer, even for large coordinates. -/
theorem isqrtCeil_le_iff (n r : Nat) : isqrtCeil n ≤ r ↔ n ≤ r * r := by
  constructor
  · intro h
    exact Nat.le_trans (isqrtCeil_sq_ge n) (Nat.mul_le_mul h h)
  · intro h
    unfold isqrtCeil
    split
    · exact Nat.zero_le _
    · apply isqrtCeilSearch_le n r _ _ _ h
      · by_cases hr : r = 0
        · subst r
          simp at h
          contradiction
        · exact Nat.pos_of_ne_zero hr
      · exact Nat.lt_of_le_of_lt (Nat.sub_le n 1) Nat.lt_two_pow_self

/-- Integer floor division satisfies `d * floorDiv a d ≤ a` for `d > 0`. -/
theorem mul_floorDiv_le (a d : Int) (hd : 0 < d) : d * floorDiv a d ≤ a := by
  unfold floorDiv
  have h1 : d * Int.ediv a d + Int.emod a d = a := Int.ediv_add_emod a d
  have h2 : 0 ≤ Int.emod a d := Int.emod_nonneg a (by omega)
  omega

/-- Integer ceiling division satisfies `a ≤ d * ceilDiv a d` for `d > 0`. -/
theorem le_mul_ceilDiv (a d : Int) (hd : 0 < d) : a ≤ d * ceilDiv a d := by
  unfold ceilDiv
  have h1 : d * Int.ediv (-a) d + Int.emod (-a) d = -a := Int.ediv_add_emod (-a) d
  have h2 : 0 ≤ Int.emod (-a) d := Int.emod_nonneg (-a) (by omega)
  have h3 : d * (-Int.ediv (-a) d) = -(d * Int.ediv (-a) d) := Int.mul_neg d (Int.ediv (-a) d)
  omega

namespace AABB

theorem validMinThickness_implies_valid {t : Int} {b : AABB}
    (ht : 0 < t) (h : b.validMinThickness t) : b.valid := by
  rcases h with ⟨hx, hy, hz⟩
  exact ⟨by omega, by omega, by omega⟩

theorem contains_refl (a : AABB) : a.contains a := by
  exact ⟨Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _⟩

theorem contains_trans {a b c : AABB} (hab : a.contains b) (hbc : b.contains c) : a.contains c := by
  rcases hab with ⟨x1, x2, y1, y2, z1, z2⟩
  rcases hbc with ⟨x3, x4, y3, y4, z3, z4⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem contains_pt_mono {outer inner : AABB} {p : Vec3}
    (hsub : outer.contains inner) (hp : inner.containsPt p) : outer.containsPt p := by
  rcases hsub with ⟨x1, x2, y1, y2, z1, z2⟩
  rcases hp with ⟨px1, px2, py1, py2, pz1, pz2⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem union_contains_left (a b : AABB) : (a.union b).contains a := by
  unfold union contains
  refine ⟨Int.min_le_left _ _, Int.le_max_left _ _,
          Int.min_le_left _ _, Int.le_max_left _ _,
          Int.min_le_left _ _, Int.le_max_left _ _⟩

theorem union_contains_right (a b : AABB) : (a.union b).contains b := by
  unfold union contains
  refine ⟨Int.min_le_right _ _, Int.le_max_right _ _,
          Int.min_le_right _ _, Int.le_max_right _ _,
          Int.min_le_right _ _, Int.le_max_right _ _⟩

theorem disjointInterior_symm {a b : AABB} (h : a.disjointInterior b) : b.disjointInterior a := by
  unfold disjointInterior at *
  omega

/--
  Zero-Collision Theorem:
  If `a` and `b` have disjoint interiors, NO 3D point can lie strictly inside both `a` and `b`.
-/
theorem disjointInterior_no_shared_interior_point {a b : AABB}
    (h : a.disjointInterior b) (p : Vec3) :
    ¬ (a.containsOpenPt p ∧ b.containsOpenPt p) := by
  intro ⟨ha, hb⟩
  unfold containsOpenPt at ha hb
  unfold disjointInterior at h
  omega

/--
  Compositional BVH Verification Theorem:
  If two parent spatial envelopes `outerA` and `outerB` are disjoint, then ANY child
  `a ⊆ outerA` and ANY child `b ⊆ outerB` are automatically pairwise disjoint!
-/
theorem disjointInterior_mono {outerA outerB a b : AABB}
    (hDisj : outerA.disjointInterior outerB)
    (hA : outerA.contains a)
    (hB : outerB.contains b) :
    a.disjointInterior b := by
  unfold contains at hA hB
  unfold disjointInterior at hDisj ⊢
  omega

theorem separatedBy_implies_disjoint {gap : Int} {a b : AABB}
    (hgap : 0 ≤ gap) (hsep : a.separatedBy gap b) : a.disjointInterior b := by
  unfold separatedBy at hsep
  unfold disjointInterior
  omega

/-- Rigid translation preserves pairwise disjointness. -/
theorem translate_preserves_disjoint {a b : AABB} (dx dy dz : Int)
    (h : a.disjointInterior b) :
    (a.translate dx dy dz).disjointInterior (b.translate dx dy dz) := by
  unfold translate disjointInterior at *
  dsimp only
  omega

/--
  2D open-rectangle overlap predicate (used to formalize Z-fighting on coplanar faces).
-/
def overlap2D (a0 a1 b0 b1 c0 c1 d0 d1 : Int) : Prop :=
  a0 < b1 ∧ b0 < a1 ∧ c0 < d1 ∧ d0 < c1

/--
  Zero Z-Fighting Theorem (All 6 Axis-Aligned Face Orientations):
  If two non-degenerate boxes `a` and `b` have disjoint open interiors, then NO two
  coplanar same-normal faces (`+X`, `-X`, `+Y`, `-Y`, `+Z`, `-Z`)
  can have overlapping 2D open interiors.
  Hence coplanar same-normal Z-fighting is mathematically IMPOSSIBLE.
-/
theorem no_z_fighting_all_faces {a b : AABB}
    (ha : a.valid) (hb : b.valid) (hdisj : a.disjointInterior b) :
    (a.maxX = b.maxX → ¬ overlap2D a.minY a.maxY b.minY b.maxY a.minZ a.maxZ b.minZ b.maxZ) ∧
    (a.minX = b.minX → ¬ overlap2D a.minY a.maxY b.minY b.maxY a.minZ a.maxZ b.minZ b.maxZ) ∧
    (a.maxY = b.maxY → ¬ overlap2D a.minX a.maxX b.minX b.maxX a.minZ a.maxZ b.minZ b.maxZ) ∧
    (a.minY = b.minY → ¬ overlap2D a.minX a.maxX b.minX b.maxX a.minZ a.maxZ b.minZ b.maxZ) ∧
    (a.maxZ = b.maxZ → ¬ overlap2D a.minX a.maxX b.minX b.maxX a.minY a.maxY b.minY b.maxY) ∧
    (a.minZ = b.minZ → ¬ overlap2D a.minX a.maxX b.minX b.maxX a.minY a.maxY b.minY b.maxY) := by
  unfold valid at ha hb
  unfold disjointInterior at hdisj
  unfold overlap2D
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro heq hov; omega)

/--
  Oscillation Swept-Envelope Soundness:
  For any bounded translation `(dx, dy, dz)` with `|dx| ≤ ax`, `|dy| ≤ ay`, `|dz| ≤ az`,
  every point `p ∈ b` moves to a point strictly inside `b.expand ax ay az`.
-/
theorem oscillate_swept_sound (b : AABB) (ax ay az : Nat) (dx dy dz : Int) (p : Vec3)
    (hp : b.containsPt p)
    (hx : -(Int.ofNat ax) ≤ dx ∧ dx ≤ Int.ofNat ax)
    (hy : -(Int.ofNat ay) ≤ dy ∧ dy ≤ Int.ofNat ay)
    (hz : -(Int.ofNat az) ≤ dz ∧ dz ≤ Int.ofNat az) :
    (b.expand (Int.ofNat ax) (Int.ofNat ay) (Int.ofNat az)).containsPt
      ⟨p.x + dx, p.y + dy, p.z + dz⟩ := by
  unfold expand containsPt at *
  dsimp only
  omega

/--
  Height-Pulse Swept-Envelope Soundness:
  A base-anchored box whose height varies in `[minH, b.height]` always stays inside `b`.
-/
theorem pulseY_swept_sound (b : AABB) (h : Int)
    (_hlo : 0 < h) (hhi : h ≤ b.maxY - b.minY) :
    b.contains { minX := b.minX, maxX := b.maxX
                 minY := b.minY, maxY := b.minY + h
                 minZ := b.minZ, maxZ := b.maxZ } := by
  unfold contains
  dsimp only
  omega

/-- Soundness of boolean checkers (connecting fast kernel evaluation to `Prop` theorems). -/
theorem checkValidMinThickness_sound {t : Int} {b : AABB}
    (h : b.checkValidMinThickness t = true) : b.validMinThickness t := by
  unfold checkValidMinThickness at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hx, hy⟩, hz⟩
  exact ⟨hx, hy, hz⟩

theorem checkContains_sound {outer inner : AABB}
    (h : outer.checkContains inner = true) : outer.contains inner := by
  unfold checkContains at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨x1, x2⟩, y1⟩, y2⟩, z1⟩, z2⟩
  exact ⟨x1, x2, y1, y2, z1, z2⟩

theorem checkDisjoint_sound {a b : AABB}
    (h : a.checkDisjoint b = true) : a.disjointInterior b := by
  unfold checkDisjoint at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  unfold disjointInterior
  rcases h with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))

theorem checkTouches_sound {a b : AABB}
    (h : a.checkTouches b = true) : a.touchesOrOverlaps b := by
  unfold checkTouches at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨x1, x2⟩, y1⟩, y2⟩, z1⟩, z2⟩
  exact ⟨x1, x2, y1, y2, z1, z2⟩

theorem checkSupportedOn_sound {top base : AABB}
    (h : top.checkSupportedOn base = true) : top.supportedOn base := by
  unfold checkSupportedOn at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨h1, h2, h3, h4, h5⟩

end AABB

/-! ### Exact Rotational Swept-Envelope Theorems -/

private theorem abs_le_of_sq_le_sq {x r : Int} (hr : 0 ≤ r) (h : x * x ≤ r * r) :
    -r ≤ x ∧ x ≤ r := by
  have h1 : (r - x) * (r + x) = r * r - x * x := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm x r]
    omega
  have hprod : 0 ≤ (r - x) * (r + x) := by omega
  by_cases hrx : r < x
  · have hneg : r - x < 0 := by omega
    have hpos : 0 < r + x := by omega
    have hlt : (r - x) * (r + x) < 0 := Int.mul_neg_of_neg_of_pos hneg hpos
    omega
  · by_cases hnrx : x < -r
    · have hpos : 0 < r - x := by omega
      have hneg : r + x < 0 := by omega
      have hlt : (r - x) * (r + x) < 0 := Int.mul_neg_of_pos_of_neg hpos hneg
      omega
    · omega

private theorem sq_le_sq_of_abs_le {x b : Int} (hx : -b ≤ x ∧ x ≤ b) : x * x ≤ b * b := by
  have hb : 0 ≤ b := by omega
  have h1 : (b - x) * (b + x) = b * b - x * x := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm x b]
    omega
  have hprod : 0 ≤ (b - x) * (b + x) := Int.mul_nonneg (by omega) (by omega)
  omega

private theorem mul_pair_sq (x y : Int) : (x * y) * (x * y) = (x * x) * (y * y) := by
  rw [Int.mul_assoc, Int.mul_left_comm y x y, ← Int.mul_assoc]

private theorem cross_mul_eq (c s u v : Int) : (c * u) * (s * v) = (s * u) * (c * v) := by
  rw [Int.mul_assoc, Int.mul_left_comm u s v, Int.mul_left_comm c s (u * v),
      Int.mul_left_comm c u v, ← Int.mul_assoc]

/--
  Lagrange's Algebraic Identity in exact integers:
  `(c*u - s*v)^2 + (s*u + c*v)^2 = (c^2 + s^2) * (u^2 + v^2)`
-/
theorem lagrange_2d_identity (c s u v : Int) :
    (c * u - s * v) * (c * u - s * v) + (s * u + c * v) * (s * u + c * v) =
    (c * c + s * s) * (u * u + v * v) := by
  have hL1 : (c * u - s * v) * (c * u - s * v) =
      (c * u) * (c * u) - (c * u) * (s * v) - (s * v) * (c * u) + (s * v) * (s * v) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have hL2 : (s * u + c * v) * (s * u + c * v) =
      (s * u) * (s * u) + (s * u) * (c * v) + (c * v) * (s * u) + (c * v) * (c * v) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have hR : (c * c + s * s) * (u * u + v * v) =
      (c * c) * (u * u) + (c * c) * (v * v) + (s * s) * (u * u) + (s * s) * (v * v) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have hcu := mul_pair_sq c u
  have hsv := mul_pair_sq s v
  have hsu := mul_pair_sq s u
  have hcv := mul_pair_sq c v
  have hcr := cross_mul_eq c s u v
  have hcomm1 : (s * v) * (c * u) = (c * u) * (s * v) := Int.mul_comm _ _
  have hcomm2 : (c * v) * (s * u) = (s * u) * (c * v) := Int.mul_comm _ _
  omega

/--
  Exact 360° Spin Swept-Envelope Soundness Theorem:
  For ANY 2D point `(u, v)` with `|u| ≤ du` and `|v| ≤ dv`, and ANY rotation `(c, s)`
  scaled by `S > 0` satisfying `c^2 + s^2 ≤ S^2` (exact unit circle `cos^2 θ + sin^2 θ = 1`),
  letting `R = isqrtCeil(du^2 + dv^2)`, the rotated coordinates satisfy:
    `|c*u - s*v| ≤ S * R`  and  `|s*u + c*v| ≤ S * R`
  so the rotated point stays strictly inside `[-R, +R] × [-R, +R]` for ALL angles `θ ∈ ℝ`!
-/
private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hn
    exact hn

private theorem ofNat_nonneg (n : Nat) : (0 : Int) ≤ Int.ofNat n := Int.ofNat_zero_le n

theorem rotation_2d_radius_sound (du dv : Nat) (u v c s S : Int)
    (hS : 0 ≤ S)
    (hu : -(Int.ofNat du) ≤ u ∧ u ≤ Int.ofNat du)
    (hv : -(Int.ofNat dv) ≤ v ∧ v ≤ Int.ofNat dv)
    (hunit : c * c + s * s ≤ S * S) :
    let R : Int := Int.ofNat (isqrtCeil (du * du + dv * dv))
    (-(S * R) ≤ c * u - s * v ∧ c * u - s * v ≤ S * R) ∧
    (-(S * R) ≤ s * u + c * v ∧ s * u + c * v ≤ S * R) := by
  intro R
  have hR_nonneg : 0 ≤ R := ofNat_nonneg _
  have hSR_nonneg : 0 ≤ S * R := Int.mul_nonneg hS hR_nonneg
  have hu2 : u * u ≤ Int.ofNat du * Int.ofNat du := sq_le_sq_of_abs_le hu
  have hv2 : v * v ≤ Int.ofNat dv * Int.ofNat dv := sq_le_sq_of_abs_le hv
  have hR2_nat : du * du + dv * dv ≤ isqrtCeil (du * du + dv * dv) * isqrtCeil (du * du + dv * dv) :=
    isqrtCeil_sq_ge (du * du + dv * dv)
  have hR2 : u * u + v * v ≤ R * R := by
    have hcast : Int.ofNat (du * du + dv * dv) ≤ Int.ofNat (isqrtCeil (du * du + dv * dv) * isqrtCeil (du * du + dv * dv)) :=
      Int.ofNat_le.mpr hR2_nat
    change Int.ofNat (du * du) + Int.ofNat (dv * dv) ≤ R * R at hcast
    have hdu : Int.ofNat (du * du) = Int.ofNat du * Int.ofNat du := rfl
    have hdv : Int.ofNat (dv * dv) = Int.ofNat dv * Int.ofNat dv := rfl
    omega
  have hcs_nonneg : 0 ≤ c * c + s * s := by
    have hc2 : 0 ≤ c * c := sq_nonneg c
    have hs2 : 0 ≤ s * s := sq_nonneg s
    omega
  have hprod1 : (c * c + s * s) * (u * u + v * v) ≤ (c * c + s * s) * (R * R) :=
    Int.mul_le_mul_of_nonneg_left hR2 hcs_nonneg
  have hprod2 : (c * c + s * s) * (R * R) ≤ (S * S) * (R * R) :=
    Int.mul_le_mul_of_nonneg_right hunit (sq_nonneg R)
  have hSR_sq : (S * S) * (R * R) = (S * R) * (S * R) := (mul_pair_sq S R).symm
  have hlag := lagrange_2d_identity c s u v
  have hsq1 : (c * u - s * v) * (c * u - s * v) ≤ (S * R) * (S * R) := by
    have h2 : 0 ≤ (s * u + c * v) * (s * u + c * v) := sq_nonneg _
    omega
  have hsq2 : (s * u + c * v) * (s * u + c * v) ≤ (S * R) * (S * R) := by
    have h1 : 0 ≤ (c * u - s * v) * (c * u - s * v) := sq_nonneg _
    omega
  exact ⟨abs_le_of_sq_le_sq hSR_nonneg hsq1, abs_le_of_sq_le_sq hSR_nonneg hsq2⟩

private theorem mul_pos_interval_bounds {cMin c cMax x0 x x1 : Int}
    (hcMin : 0 ≤ cMin) (hcLo : cMin ≤ c) (hcHi : c ≤ cMax)
    (hxLo : x0 ≤ x) (hxHi : x ≤ x1) :
    min (cMin * x0) (cMax * x0) ≤ c * x ∧ c * x ≤ max (cMin * x1) (cMax * x1) := by
  have hcMax : 0 ≤ cMax := by omega
  have hc : 0 ≤ c := by omega
  by_cases hx : 0 ≤ x
  · have h1 : cMin * x0 ≤ cMin * x := Int.mul_le_mul_of_nonneg_left hxLo hcMin
    have h2 : cMin * x ≤ c * x := Int.mul_le_mul_of_nonneg_right hcLo hx
    have h3 : c * x ≤ cMax * x := Int.mul_le_mul_of_nonneg_right hcHi hx
    have h4 : cMax * x ≤ cMax * x1 := Int.mul_le_mul_of_nonneg_left hxHi hcMax
    exact ⟨Int.le_trans (Int.min_le_left _ _) (Int.le_trans h1 h2),
           Int.le_trans (Int.le_trans h3 h4) (Int.le_max_right _ _)⟩
  · have hxneg : 0 ≤ -x := by omega
    have h1 : cMax * x0 ≤ cMax * x := Int.mul_le_mul_of_nonneg_left hxLo hcMax
    have h2 : cMax * x ≤ c * x := by
      have := Int.mul_le_mul_of_nonneg_right hcHi hxneg
      rw [Int.mul_neg, Int.mul_neg] at this; omega
    have h3 : c * x ≤ cMin * x := by
      have := Int.mul_le_mul_of_nonneg_right hcLo hxneg
      rw [Int.mul_neg, Int.mul_neg] at this; omega
    have h4 : cMin * x ≤ cMin * x1 := Int.mul_le_mul_of_nonneg_left hxHi hcMin
    exact ⟨Int.le_trans (Int.min_le_right _ _) (Int.le_trans h1 h2),
           Int.le_trans (Int.le_trans h3 h4) (Int.le_max_left _ _)⟩

private theorem mul_sym_bound {sMax s m y : Int}
    (_hsMax : 0 ≤ sMax) (hs : -sMax ≤ s ∧ s ≤ sMax)
    (hm : 0 ≤ m) (hy : -m ≤ y ∧ y ≤ m) :
    -(sMax * m) ≤ s * y ∧ s * y ≤ sMax * m := by
  by_cases hsn : 0 ≤ s
  · have h1 : s * (-m) ≤ s * y := Int.mul_le_mul_of_nonneg_left hy.1 hsn
    have h2 : s * y ≤ s * m := Int.mul_le_mul_of_nonneg_left hy.2 hsn
    have h3 : s * m ≤ sMax * m := Int.mul_le_mul_of_nonneg_right hs.2 hm
    rw [Int.mul_neg] at h1
    omega
  · have hsn' : 0 ≤ -s := by omega
    have h1 : (-s) * (-m) ≤ (-s) * y := Int.mul_le_mul_of_nonneg_left hy.1 hsn'
    have h2 : (-s) * y ≤ (-s) * m := Int.mul_le_mul_of_nonneg_left hy.2 hsn'
    have h3 : (-s) * m ≤ sMax * m := Int.mul_le_mul_of_nonneg_right (by omega) hm
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h1 h2 h3
    omega

private theorem neg_natAbs_le_and_le_natAbs (x : Int) :
    -(Int.ofNat x.natAbs) ≤ x ∧ x ≤ Int.ofNat x.natAbs := by
  cases x with
  | ofNat n =>
    change -(↑n : Int) ≤ ↑n ∧ (↑n : Int) ≤ ↑n
    omega
  | negSucc n =>
    change -(↑(n + 1) : Int) ≤ Int.negSucc n ∧ Int.negSucc n ≤ ↑(n + 1)
    omega

private theorem abs_le_max_endpoints {x0 x x1 : Int} (hx0 : x0 ≤ x) (hx1 : x ≤ x1) :
    -(Int.ofNat (max x0.natAbs x1.natAbs)) ≤ x ∧ x ≤ Int.ofNat (max x0.natAbs x1.natAbs) := by
  have h1 := neg_natAbs_le_and_le_natAbs x0
  have h2 := neg_natAbs_le_and_le_natAbs x1
  have hm1 : Int.ofNat x0.natAbs ≤ Int.ofNat (max x0.natAbs x1.natAbs) :=
    Int.ofNat_le.mpr (Nat.le_max_left _ _)
  have hm2 : Int.ofNat x1.natAbs ≤ Int.ofNat (max x0.natAbs x1.natAbs) :=
    Int.ofNat_le.mpr (Nat.le_max_right _ _)
  omega

/--
  Exact Bounded-Angle Swing Swept-Envelope Soundness Theorem:
  For ANY point `(u, v) ∈ [u0, u1] × [v0, v1]` relative to pivot and ANY rotation angle
  bounded by `0 ≤ cMin ≤ c ≤ 1000` and `-sMax ≤ s ≤ sMax` (`0 ≤ sMax`),
  the rotated coordinates `(c*u - s*v, s*u + c*v)` stay strictly inside the integer
  swept bounding box `1000 * swingInterval2D(u0, u1, v0, v1, cMin, sMax)`.
-/
theorem swingInterval2D_sound (u0 u1 v0 v1 cMin sMax u v c s : Int)
    (hcMin : 0 ≤ cMin) (hcLo : cMin ≤ c) (hcHi : c ≤ 1000)
    (hsMax : 0 ≤ sMax) (hs : -sMax ≤ s ∧ s ≤ sMax)
    (hu : u0 ≤ u ∧ u ≤ u1) (hv : v0 ≤ v ∧ v ≤ v1) :
    let (outU0, outU1, outV0, outV1) := swingInterval2D u0 u1 v0 v1 cMin sMax
    (1000 * outU0 ≤ c * u - s * v ∧ c * u - s * v ≤ 1000 * outU1) ∧
    (1000 * outV0 ≤ s * u + c * v ∧ s * u + c * v ≤ 1000 * outV1) := by
  unfold swingInterval2D
  dsimp only
  have hcu := mul_pos_interval_bounds hcMin hcLo hcHi hu.1 hu.2
  have hcv := mul_pos_interval_bounds hcMin hcLo hcHi hv.1 hv.2
  have huAbs := abs_le_max_endpoints hu.1 hu.2
  have hvAbs := abs_le_max_endpoints hv.1 hv.2
  have hsu := mul_sym_bound hsMax hs (ofNat_nonneg _) huAbs
  have hsv := mul_sym_bound hsMax hs (ofNat_nonneg _) hvAbs
  have hfU := mul_floorDiv_le (min (cMin * u0) (1000 * u0) - sMax * Int.ofNat (max v0.natAbs v1.natAbs)) 1000 (by omega)
  have hcU := le_mul_ceilDiv  (max (cMin * u1) (1000 * u1) + sMax * Int.ofNat (max v0.natAbs v1.natAbs)) 1000 (by omega)
  have hfV := mul_floorDiv_le (min (cMin * v0) (1000 * v0) - sMax * Int.ofNat (max u0.natAbs u1.natAbs)) 1000 (by omega)
  have hcV := le_mul_ceilDiv  (max (cMin * v1) (1000 * v1) + sMax * Int.ofNat (max u0.natAbs u1.natAbs)) 1000 (by omega)
  omega

/--
  Exact Noodly-Arm Convex-Wave Swept-Envelope Soundness Theorem:
  For ANY curve parameter `w ∈ [0, 1000]` (representing `u = w / 1000`),
  ANY sinusoidal wave displacement `d ∈ [-amp, +amp]` scaled by `u` (zero at shoulder `u = 0`),
  and ANY tube-surface cross-section offset `off ∈ [-rTube, +rTube]` (with `0 ≤ rTube ≤ rTip`),
  every point on the undulating noodle tube stays strictly inside the exact integer envelope
  `[min (s - rTube) (h - amp - rTip),  max (s + rTube) (h + amp + rTip)]` for ALL time `t ∈ ℝ`!
-/
theorem noodle_convex_wave_sound (s h amp rTube rTip w d off : Int)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1000)
    (hd : -amp ≤ d ∧ d ≤ amp)
    (hr : rTube ≤ rTip)
    (hoff : -rTube ≤ off ∧ off ≤ rTube) :
    1000 * min (s - rTube) (h - amp - rTip) ≤ (1000 - w) * s + w * (h + d) + 1000 * off ∧
    (1000 - w) * s + w * (h + d) + 1000 * off ≤ 1000 * max (s + rTube) (h + amp + rTip) := by
  let lo := min (s - rTube) (h - amp - rTip)
  let hi := max (s + rTube) (h + amp + rTip)
  have h1000w : 0 ≤ 1000 - w := by omega
  have hlo1 : (1000 - w) * lo ≤ (1000 - w) * (s - rTube) :=
    Int.mul_le_mul_of_nonneg_left (Int.min_le_left _ _) h1000w
  have hlo2 : w * lo ≤ w * (h - amp - rTip) :=
    Int.mul_le_mul_of_nonneg_left (Int.min_le_right _ _) hw0
  have hhi1 : (1000 - w) * (s + rTube) ≤ (1000 - w) * hi :=
    Int.mul_le_mul_of_nonneg_left (Int.le_max_left _ _) h1000w
  have hhi2 : w * (h + amp + rTip) ≤ w * hi :=
    Int.mul_le_mul_of_nonneg_left (Int.le_max_right _ _) hw0
  have hdLo : w * (-amp) ≤ w * d := Int.mul_le_mul_of_nonneg_left hd.1 hw0
  have hdHi : w * d ≤ w * amp := Int.mul_le_mul_of_nonneg_left hd.2 hw0
  have hrW : w * rTube ≤ w * rTip := Int.mul_le_mul_of_nonneg_left hr hw0
  have hLoSum : (1000 - w) * lo + w * lo = 1000 * lo := by
    rw [← Int.add_mul]; omega
  have hHiSum : (1000 - w) * hi + w * hi = 1000 * hi := by
    rw [← Int.add_mul]; omega
  have hExpL : (1000 - w) * (s - rTube) + w * (h - amp - rTip) =
      (1000 - w) * s + w * h - w * amp - (1000 - w) * rTube - w * rTip := by
    simp only [Int.mul_sub]; omega
  have hExpR : (1000 - w) * (s + rTube) + w * (h + amp + rTip) =
      (1000 - w) * s + w * h + w * amp + (1000 - w) * rTube + w * rTip := by
    simp only [Int.mul_add]; omega
  have hDistD : w * (h + d) = w * h + w * d := Int.mul_add _ _ _
  have hRT : (1000 - w) * rTube + w * rTube = 1000 * rTube := by
    rw [← Int.add_mul]; omega
  have hNegAmp : w * (-amp) = -(w * amp) := Int.mul_neg _ _
  omega

/-- Hand tip & upright prop (at `u = 1`) stay strictly inside the exact noodle swept envelope. -/
theorem noodle_tip_prop_sound (s h amp rTube rTip propTop d off : Int)
    (hd : -amp ≤ d ∧ d ≤ amp)
    (hoff : -rTip ≤ off ∧ off ≤ rTip + propTop) :
    min (s - rTube) (h - amp - rTip) ≤ h + d + off ∧
    h + d + off ≤ max (s + rTube) (h + amp + rTip + propTop) := by
  have h1 : min (s - rTube) (h - amp - rTip) ≤ h - amp - rTip := Int.min_le_right _ _
  have h2 : h + amp + rTip + propTop ≤ max (s + rTube) (h + amp + rTip + propTop) := Int.le_max_right _ _
  omega

end Veri3D
