import VertexDecision.UniversalDistanceDesign
import VertexDecision.UniversalParts
import VertexDecision.UniversalWriteMove

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

variable {S T : Set V2} {c d : V2} {f : V2 → V2}

def Box (c : V2) (r : ℝ) (S : Set V2) := ∀ x ∈ S, dist x c ≤ r

theorem Box.hull (h : Box c r S) : Box c r (convexHull ℝ S) :=
  fun _ hx => convexHull_min (show S ⊆ Metric.closedBall c r from fun _ a => h _ a)
    (convex_closedBall _ _) hx

theorem Box.mono (h : Box c r S) (k : r ≤ s) : Box c s S :=
  fun _ hx => (h _ hx).trans k

theorem Box.transfer {t : ℝ} (h : Box c r S) (shift : dist c d ≤ s) (sum : r+s ≤ t) :
    Box d t S := fun x hx =>
  (dist_triangle _ _ _).trans ((add_le_add (h x hx) shift).trans sum)

theorem Box.clear (h : Box c r S) (k : Box d s T) (apart : r+s < dist c d) :
    Disjoint (convexHull ℝ S) (convexHull ℝ T) := by
  apply Set.disjoint_left.mpr
  intro x i j
  exact apart.not_ge ((dist_triangle c x d).trans
    (add_le_add ((dist_comm _ _).trans_le (h.hull x i)) (k.hull x j)))

theorem Box.sites (h : Box (site a) 150 S) (k : Box (site b) 150 T)
    (ne : a ≠ b) {x y : V2} (hx : x ∈ convexHull ℝ S) (hy : y ∈ convexHull ℝ T) :
    500 ≤ dist x y := by
  have l := h.hull x hx
  rw [dist_comm] at l
  linarith only [l,k.hull y hy,dist_triangle4 (site a) x y (site b),address_pitch ne]

theorem Box.stations (h : Box (site a) 150 S) (k : Box (site b) 150 T) (ne : a ≠ b) :
    Disjoint (convexHull ℝ S) (convexHull ℝ T) :=
  h.clear k (lt_of_lt_of_le (by norm_num) (address_pitch ne))

theorem Box.at_design (D : Design Q s)
    (h : Box (a.val.port.centerAt D.F D.W) 150 S)
    (k : Box (b.val.port.centerAt D.F D.W) 150 T) (ne : a ≠ b) :
    Disjoint (convexHull ℝ S) (convexHull ℝ T) :=
  h.clear k (lt_trans (by norm_num) (address_moved D ne))

theorem rigid_bound (rig : sq2 (x-y) = sq2 (c-d)) (h : dist c d ≤ 61) :
    dist x y ≤ 87 := by
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at rig
  simp only [Prod.dist_eq,max_le_iff,Real.dist_eq,abs_le] at h ⊢
  have e : (c.1-d.1)^2 ≤ 61^2 := by nlinarith [h.1]
  have t : (c.2-d.2)^2 ≤ 61^2 := by nlinarith [h.2]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> nlinarith only [rig,e,t,sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]

theorem Box.rotate (h : Box c 61 S) (rig : ∀ x, sq2 (f x-f c) = sq2 (x-c))
    (delta : dist (f c) d ≤ 55) : Box d 142 (f '' S) := by
  rintro _ ⟨x,hx,rfl⟩
  exact (dist_triangle _ _ _).trans
    ((add_le_add (rigid_bound (rig x) (h x hx)) delta).trans (by norm_num))

theorem Box.motion (h : Box c 61 S) (M : Motion)
    (delta : dist (M.go c) d ≤ 55) : Box d 142 (M.go '' S) :=
  h.rotate (fun x => Lock.Plate.world_dist M.basis x c) delta

theorem Box.translate (h : Box c 61 S) (t : V2) (delta : dist (c+t) d ≤ 55) :
    Box d 142 ((fun x => x+t) '' S) :=
  h.rotate (fun _ => by rw [add_sub_add_right_eq_sub]) delta

theorem Box.extend (h : Box c 142 S) (k : ∀ y ∈ T, ∃ x ∈ S, dist y x ≤ 8) :
    Box c 150 T := by
  intro y hy
  obtain ⟨x,hx,l⟩ := k y hy
  exact (dist_triangle _ _ _).trans ((add_le_add l (h x hx)).trans (by norm_num))

end VertexDecision.Universal.Distance
