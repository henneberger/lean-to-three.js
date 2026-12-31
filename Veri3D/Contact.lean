import Veri3D.Theorems

namespace Veri3D.Contact

/- World coordinates in micrometres. The renderer submits a finite vertex set
   per convex piece. A certificate can be reused for any triangle, segment or
   convex interpolation of these vertices, including sweeps between frames. -/
structure Hull where
  bounds : AABB
  points : List Vec3

structure Plane where
  normal : Vec3
  limit : Int

def dot (n v : Vec3) : Int := n.x * v.x + n.y * v.y + n.z * v.z

def inside (b : AABB) (v : Vec3) : Bool :=
  decide (b.minX ≤ v.x) && decide (v.x ≤ b.maxX) &&
  decide (b.minY ≤ v.y) && decide (v.y ≤ b.maxY) &&
  decide (b.minZ ≤ v.z) && decide (v.z ≤ b.maxZ)

def certified (a : Hull) : Bool :=
  !a.points.isEmpty && a.points.all (fun v => inside a.bounds v)

/-- Support of the unit rounding cube in direction n. -/
def margin (n : Vec3) : Int :=
  max n.x (-n.x) + max n.y (-n.y) + max n.z (-n.z)

def separated (a b : Hull) (p : Plane) : Bool :=
  a.points.all (fun v => decide (dot p.normal v ≤ p.limit)) &&
  b.points.all (fun v => decide (p.limit + margin p.normal + margin p.normal < dot p.normal v))

def apart (a b : AABB) : Bool :=
  decide (a.maxX + 2 < b.minX) || decide (b.maxX + 2 < a.minX) ||
  decide (a.maxY + 2 < b.minY) || decide (b.maxY + 2 < a.minY) ||
  decide (a.maxZ + 2 < b.minZ) || decide (b.maxZ + 2 < a.minZ)

def within (a b : AABB) : Bool :=
  decide (a.minX ≤ b.minX) && decide (b.maxX ≤ a.maxX) &&
  decide (a.minY ≤ b.minY) && decide (b.maxY ≤ a.maxY) &&
  decide (a.minZ ≤ b.minZ) && decide (b.maxZ ≤ a.maxZ)

def accepts (room : AABB) (moving obstacles : List Hull)
    (propose : Hull → Hull → Plane) : Bool :=
  moving.all (fun a => within room a.bounds &&
    obstacles.all (fun b => apart a.bounds b.bounds || separated a b (propose a b)))

/-- Rational world point represented by a numerator and a positive denominator. -/
structure Point where
  v : Vec3
  d : Int
  pos : 0 < d

/-- Convex hull by closed supporting halfspaces. No floating point arithmetic. -/
def InHull (a : Hull) (q : Point) : Prop :=
  ∀ n : Vec3, ∀ k : Int,
    (∀ v ∈ a.points, dot n v ≤ k) → dot n q.v ≤ k * q.d

theorem vertex {a : Hull} {v : Vec3} (hv : v ∈ a.points) :
    InHull a ⟨v,1,by decide⟩ := by
  intro n k h
  exact (Int.mul_one k).symm ▸ h v hv

/-- Homogeneous positive sums give arbitrary rational convex combinations.
    In particular, every point of every interpolated triangle is covered. -/
theorem blend {a : Hull} {p q : Point} (hp : InHull a p) (hq : InHull a q)
    (i j : Int) (hi : 0 ≤ i) (hj : 0 ≤ j) (hd : 0 < i*p.d + j*q.d) :
    InHull a ⟨⟨i*p.v.x+j*q.v.x, i*p.v.y+j*q.v.y, i*p.v.z+j*q.v.z⟩,
      i*p.d+j*q.d, hd⟩ := by
  intro n k h
  have hi' := Int.mul_le_mul_of_nonneg_left (hp n k h) hi
  have hj' := Int.mul_le_mul_of_nonneg_left (hq n k h) hj
  have aux (u w t : Int) : u * (w * t) = w * (u * t) := by
    rw [← Int.mul_assoc, Int.mul_comm u w, Int.mul_assoc]
  simp only [dot, Int.mul_add] at hi' hj' ⊢
  simp only [aux n.x i, aux n.x j, aux n.y i, aux n.y j, aux n.z i, aux n.z j,
    aux k i, aux k j]
  omega

def InBounds (a : AABB) (q : Point) : Prop :=
  a.minX*q.d ≤ q.v.x ∧ q.v.x ≤ a.maxX*q.d ∧
  a.minY*q.d ≤ q.v.y ∧ q.v.y ≤ a.maxY*q.d ∧
  a.minZ*q.d ≤ q.v.z ∧ q.v.z ≤ a.maxZ*q.d

private theorem inside_sound {b : AABB} {v : Vec3} (h : inside b v = true) :
    b.containsPt v := by
  simp only [inside, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold AABB.containsPt
  omega

theorem bounded {a : Hull} {q : Point} (ha : certified a = true)
    (hp : InHull a q) : InBounds a.bounds q := by
  simp only [certified, Bool.and_eq_true, List.all_eq_true] at ha
  have h := fun v hv => inside_sound (ha.2 v hv)
  unfold AABB.containsPt at h
  have x := hp ⟨1,0,0⟩ a.bounds.maxX (by intro v hv; simp [dot]; exact (h v hv).2.1)
  have y := hp ⟨0,1,0⟩ a.bounds.maxY (by intro v hv; simp [dot]; exact (h v hv).2.2.2.1)
  have z := hp ⟨0,0,1⟩ a.bounds.maxZ (by intro v hv; simp [dot]; exact (h v hv).2.2.2.2.2)
  have X := hp ⟨-1,0,0⟩ (-a.bounds.minX) (by intro v hv; simp [dot]; exact (h v hv).1)
  have Y := hp ⟨0,-1,0⟩ (-a.bounds.minY) (by intro v hv; simp [dot]; exact (h v hv).2.2.1)
  have Z := hp ⟨0,0,-1⟩ (-a.bounds.minZ) (by intro v hv; simp [dot]; exact (h v hv).2.2.2.2.1)
  simp [dot, Int.neg_mul] at x y z X Y Z
  unfold InBounds
  omega

/-- A hull expanded by a one-micrometre cube. -/
def Near (a : Hull) (q : Point) : Prop :=
  ∀ n : Vec3, ∀ k : Int,
    (∀ v ∈ a.points, dot n v ≤ k) → dot n q.v ≤ (k + margin n) * q.d

theorem near_of_in {a : Hull} {q : Point} (h : InHull a q) : Near a q := by
  intro n k hk
  exact Int.le_trans (h n k hk) (Int.mul_le_mul_of_nonneg_right
    (by unfold margin; omega) (Int.le_of_lt q.pos))

private theorem component (n x y d : Int) (lo : x-d ≤ y) (hi : y ≤ x+d) :
    n*y ≤ n*x + max n (-n)*d := by
  by_cases hn : 0 ≤ n
  · rw [(show max n (-n) = n by omega), ← Int.mul_add]
    exact Int.mul_le_mul_of_nonneg_left hi hn
  · rw [(show max n (-n) = -n by omega), Int.neg_mul, ← Int.sub_eq_add_neg, ← Int.mul_sub]
    exact Int.mul_le_mul_of_nonpos_left (by omega) lo

/-- This includes rational points within one micrometre of a hull, even
    when different coordinates round in different directions. -/
theorem rounding {a : Hull} {q : Point} (h : InHull a q) (v : Vec3)
    (hx : q.v.x-q.d ≤ v.x ∧ v.x ≤ q.v.x+q.d)
    (hy : q.v.y-q.d ≤ v.y ∧ v.y ≤ q.v.y+q.d)
    (hz : q.v.z-q.d ≤ v.z ∧ v.z ≤ q.v.z+q.d) :
    Near a ⟨v,q.d,q.pos⟩ := by
  intro n k hk
  have x := component n.x _ _ _ hx.1 hx.2
  have y := component n.y _ _ _ hy.1 hy.2
  have z := component n.z _ _ _ hz.1 hz.2
  have b := h n k hk
  simp only [dot, margin, Int.add_mul] at b ⊢
  omega

private def expand (b : AABB) : AABB :=
  ⟨b.minX-1,b.maxX+1,b.minY-1,b.maxY+1,b.minZ-1,b.maxZ+1⟩

private theorem near_bounded {a : Hull} {q : Point} (ha : certified a = true)
    (hp : Near a q) : InBounds (expand a.bounds) q := by
  simp only [certified, Bool.and_eq_true, List.all_eq_true] at ha
  have h := fun v hv => inside_sound (ha.2 v hv)
  unfold AABB.containsPt at h
  have x := hp ⟨1,0,0⟩ a.bounds.maxX (by intro v hv; simp [dot]; exact (h v hv).2.1)
  have y := hp ⟨0,1,0⟩ a.bounds.maxY (by intro v hv; simp [dot]; exact (h v hv).2.2.2.1)
  have z := hp ⟨0,0,1⟩ a.bounds.maxZ (by intro v hv; simp [dot]; exact (h v hv).2.2.2.2.2)
  have X := hp ⟨-1,0,0⟩ (-a.bounds.minX) (by intro v hv; simp [dot]; exact (h v hv).1)
  have Y := hp ⟨0,-1,0⟩ (-a.bounds.minY) (by intro v hv; simp [dot]; exact (h v hv).2.2.1)
  have Z := hp ⟨0,0,-1⟩ (-a.bounds.minZ) (by intro v hv; simp [dot]; exact (h v hv).2.2.2.2.1)
  simp [dot, margin, Int.neg_mul, Int.add_mul, show max (1:Int) (-1) = 1 by decide, show max (-1:Int) 1 = 1 by decide] at x y z X Y Z
  simp only [InBounds, expand, Int.add_mul, Int.sub_mul, Int.one_mul]
  omega

theorem separated_sound {a b : Hull} {p : Plane} (h : separated a b p = true)
    {q : Point} (ha : Near a q) (hb : Near b q) : False := by
  simp only [separated, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have left := ha p.normal p.limit h.1
  have right := hb ⟨-p.normal.x,-p.normal.y,-p.normal.z⟩ (-(p.limit + margin p.normal + margin p.normal)-1) (by
    intro v hv
    have hh := h.2 v hv
    simp only [dot, Int.neg_mul] at hh ⊢
    omega)
  have rev : margin ⟨-p.normal.x,-p.normal.y,-p.normal.z⟩ = margin p.normal := by
    unfold margin
    dsimp
    omega
  rw [rev] at right
  simp only [dot, Int.neg_mul, Int.sub_mul, Int.add_mul, Int.one_mul] at right left
  have := q.pos
  omega

theorem robust {room : AABB} {moving obstacles : List Hull} {propose}
    (ok : accepts room moving obstacles propose = true)
    (cm : ∀ a ∈ moving, certified a = true)
    (co : ∀ b ∈ obstacles, certified b = true)
    {a : Hull} (ha : a ∈ moving) {q : Point} (hq : Near a q) :
    ∀ b ∈ obstacles, ¬ Near b q := by
  simp only [accepts, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true] at ok
  intro b hb hq'
  rcases (ok a ha).2 b hb with d | d
  · have h := near_bounded (cm a ha) hq
    have k := near_bounded (co b hb) hq'
    simp only [InBounds, expand, Int.sub_mul, Int.add_mul, Int.one_mul] at h k
    simp only [apart, Bool.or_eq_true, decide_eq_true_eq] at d
    rcases d with (((((e|e)|e)|e)|e)|e) <;>
      have he := Int.mul_lt_mul_of_pos_right e q.pos <;>
      rw [Int.add_mul] at he <;> omega
  · exact separated_sound d hq hq'

theorem accepts_sound {room : AABB} {moving obstacles : List Hull} {propose}
    (ok : accepts room moving obstacles propose = true)
    (cm : ∀ a ∈ moving, certified a = true)
    (co : ∀ b ∈ obstacles, certified b = true)
    {a : Hull} (ha : a ∈ moving) {q : Point} (hq : InHull a q) :
    InBounds room q ∧ ∀ b ∈ obstacles, ¬ InHull b q := by
  have safe := robust ok cm co ha (near_of_in hq)
  simp only [accepts, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true] at ok
  have h := bounded (cm a ha) hq
  unfold InBounds at h
  constructor
  · have hw := (ok a ha).1
    simp only [within, Bool.and_eq_true, decide_eq_true_eq] at hw
    rcases hw with ⟨⟨⟨⟨⟨a1,a2⟩,a3⟩,a4⟩,a5⟩,a6⟩
    have mul := fun {x y : Int} (e : x ≤ y) => Int.mul_le_mul_of_nonneg_right e (Int.le_of_lt q.pos)
    have := mul a1; have := mul a2; have := mul a3
    have := mul a4; have := mul a5; have := mul a6
    unfold InBounds
    omega
  · exact fun b hb h => safe b hb (near_of_in h)

/-- The exact swept representation used by the viewer concatenates the two
    vertex sets. A check of that hull covers every rational interpolation
    between any points of the two endpoint hulls, even for a deforming mesh. -/
theorem step_safe {room : AABB} {moving obstacles : List Hull} {propose}
    (ok : accepts room moving obstacles propose = true)
    (cm : ∀ a ∈ moving, certified a = true)
    (co : ∀ b ∈ obstacles, certified b = true)
    {a first last : Hull} (ha : a ∈ moving)
    (join : a.points = first.points ++ last.points)
    {p q : Point} (hp : InHull first p) (hq : InHull last q)
    (i j : Int) (hi : 0 ≤ i) (hj : 0 ≤ j) (hd : 0 < i*p.d + j*q.d) :
    let r : Point := ⟨⟨i*p.v.x+j*q.v.x, i*p.v.y+j*q.v.y, i*p.v.z+j*q.v.z⟩,
      i*p.d+j*q.d, hd⟩
    InBounds room r ∧ ∀ b ∈ obstacles, ¬ InHull b r := by
  have p' : InHull a p := by
    intro n k h
    rw [join] at h
    exact hp n k (fun v hv => h v (List.mem_append_left _ hv))
  have q' : InHull a q := by
    intro n k h
    rw [join] at h
    exact hq n k (fun v hv => h v (List.mem_append_right _ hv))
  exact accepts_sound ok cm co ha (blend p' q' i j hi hj hd)

end Veri3D.Contact
