import VertexDecision.UniversalDistanceTight

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

variable {L : ℕ} {v w₀ : Node} {g k : Pt} {b₀ : ℤ}
    {S T : Set V2}

theorem spacing {c : ℤ} (d : ¬ near c g k) : 2*(c:ℝ) ≤ dist (center g) (center k) := by
  by_contra! low
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at low
  simp only [center,abs_lt] at low
  have x : |(g.1:ℝ)-k.1| < c := abs_lt.mpr ⟨by linarith,by linarith⟩
  have y : |(g.2:ℝ)-k.2| < c := abs_lt.mpr ⟨by linarith,by linarith⟩
  exact d ⟨by exact_mod_cast x,by exact_mod_cast y⟩

theorem along_wire (p : Port) (i : ℤ) (lo : 0 ≤ i) (hi : i ≤ 46) :
    dist (center (p.point i)) (focus p.slot p.num) ≤ 92 := by
  have a := p.short (k:=i) (l:=47) (by rw [abs_of_nonneg lo]; omega)
  have x : |((p.point i).1:ℝ)-p.base.1| ≤ 46 := by
    exact_mod_cast (show |(p.point i).1-p.base.1| ≤ 46 by have := a.1; omega)
  have y : |((p.point i).2:ℝ)-p.base.2| ≤ 46 := by
    exact_mod_cast (show |(p.point i).2-p.base.2| ≤ 46 by have := a.2; omega)
  rw [← Port.site p,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
  simp only [center,abs_le] at x y ⊢
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem pad_center (h : g ∈ carrier L designs v)
    (a : Box (center g) 9 S) (b : Box (focus z i) 82 T) :
    Disjoint (convexHull ℝ S) (convexHull ℝ T) :=
  a.clear b (lt_of_lt_of_le (by norm_num) (spacing (free h z i)))

theorem pad_pad (h : g ∈ carrier L designs v) (j : k ∈ carrier L designs w₀)
    (a : Box (center g) 9 S) (b : Box (center k) 9 T) (ne : v ≠ w₀) :
    Disjoint (convexHull ℝ S) (convexHull ℝ T) :=
  a.clear b (lt_of_lt_of_le (by norm_num) (spacing (carrier_apart ne h j)))

theorem pad_wire (h : g ∈ carrier L designs v) (j : p.Used L) (lo : 0 ≤ b₀)
    (hi : b₀ ≤ 46) (a : Box (center g) 9 S) (b : Box (center (p.point b₀)) 32 T)
    (ne : v ≠ p.owns) : Disjoint (convexHull ℝ S) (convexHull ℝ T) := by
  have large : ¬ near 21 g (p.point b₀) := by
    intro nearG
    apply ne
    apply Port.exclusive j h
    have low : 25 ≤ b₀ := by
      by_contra! bad
      exact free h p.slot p.num ((nearG.plus (p.short (l:=25)
        (by rw [abs_of_nonneg lo]; exact bad))).mono (by decide))
    have m := p.distance b₀ 46
    simp only [near,abs_eq_max_neg] at nearG m ⊢
    omega
  exact a.clear b (lt_of_lt_of_le (by norm_num) (spacing large))

theorem cable (lo : 0 ≤ b₀) (hi : b₀ ≤ 46)
    (a : Box (center (p.point b₀)) 32 S) : Box (focus p.slot p.num) 150 S :=
  a.transfer (along_wire _ _ lo hi) (by norm_num)

theorem different (ne : z ≠ w ∨ i ≠ j)
    (a : Box (focus z i) 150 S) (b : Box (focus w j) 150 T) :
    Disjoint (convexHull ℝ S) (convexHull ℝ T) :=
  a.clear b (lt_of_lt_of_le (by norm_num) (pitch ne))

theorem Bounded.shift_box {D : Design Q s} (b : Bounded D (1/100)) (h : v.used (n+3*m))
    (a : Box (moved D.F D.W v g) r S) : Box (Trace.center g) (r+1/100) S :=
  a.transfer (drift (b v h)) le_rfl

theorem Registered.grow {h : 0 < u} {D : Design Q s} {M : Lattice.Parts Q → Motion}
    (hu : 10^9 ≤ u) (b : Bounded D (1/100)) (r : Registered D h M) (e : Local h M)
    {k : Lattice.Parts Q}
    (within : ∀ x ∈ S, ∃ y ∈ convexHull ℝ (area h (scaledM (unit u) M) k), dist x y ≤ 8) :
    Box (site k.1) 82 S := by
  intro x hx
  obtain ⟨y,hy,q⟩ := within x hx
  exact (dist_triangle _ _ _).trans
    ((add_le_add q ((r.tight hu b e k).hull _ hy)).trans (by norm_num))

end VertexDecision.Universal.Distance
