import VertexDecision.UniversalCompassRoom

noncomputable section
namespace VertexDecision.Universal.Compass
open Flare Tilt VertexDecision.Dyadic SmallRoot
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Cap Cap.Pins Branches

variable {U K R : Type} {A : Pins U K R} {P : A.Ancestry}
    {C M : R → P2} {w : U → ℝ}

def extent (A : Pins U K R) (f : R → V2) (x : R) := |(f x).1-(f (A.along x)).1|

structure Local (P : A.Ancestry) (C : R → P2) (u : U) (f : R → V2) : Prop where
  separate : ∀ x y, A.owner x = u → A.owner y = u → x ≠ y → (f x).1 ≠ (f y).1
  first : ∀ x y, A.owner x = u → A.owner y = u → x ≠ y →
    (u ≠ P.root ∧ x = P.entry u) → (f x).1 < (f y).1
  desc : A.owner A.root = u → (f A.root).2 < (f A.plates.start).2
  room : ∀ x z, A.owner x = u → (A.point z = A.point x ∨ A.point z = A.point (A.along x)) →
    Room A C (A.owner z) (extent A f x)

theorem Room.shrink {v : U} {a b : ℝ} (h : Room A C v a) (r : 0 ≤ b) (p : b ≤ a) :
    Room A C v b := by
  intro x y e f d
  obtain ⟨i,j,u,k,t⟩ := h x y e f d
  exact ⟨i,j,u,k,(pow_le_pow_left₀ r p 2).trans_lt t⟩

theorem given (h : A.ConvexRows (real2 ∘ C)) (t : Prototype P M w)
    (m : A.Same C M) (ax : A.DistinctX (real2 ∘ M)) (down : A.Descends M)
    (u : U) : Local P C u (real2 ∘ M) := by
  refine ⟨fun x y a b => ax x y (a.trans b.symm),?_,fun _ => down,?_⟩
  · rintro x y _ b ne ⟨d,rfl⟩
    exact t.incoming u d y b ne.symm
  intro x z _ a
  have v : A.touches x (A.owner z) :=
    a.imp (fun b => ⟨z,rfl,b⟩) (fun b => ⟨z,rfl,b⟩)
  exact (necessary h t m _).shrink (abs_nonneg _) (t.span x _ v).le

def increment (b : ℕ) : ℝ := ((2:ℝ)^(4*b+4))⁻¹

theorem enlarge {b : ℕ} {x y : ℝ} (a : SmallRat b x) (d : SmallRat b y) (lt : x^2 < y) :
    (x+increment b)^2 < y := by
  have g := (d.sub (a.pow 2)).gap (sub_pos.mpr lt).ne'
  rw [abs_of_pos (sub_pos.mpr lt)] at g
  let k := (2:ℝ)^b
  have j : 1 ≤ k := one_le_pow₀ (by norm_num)
  have l : x ≤ k := (le_abs_self x).trans a.le
  have e : 0 < increment b := by unfold increment; positivity
  have s : increment b ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have f : ((2:ℝ)^(b+b*2+1))⁻¹ = 8*k*increment b := by
    unfold k increment
    rw [show 4*b+4 = (b+b*2+1)+b+3 by omega,pow_add _ _ 3,pow_add _ _ b]
    field_simp
    ring
  rw [f] at g
  nlinarith only [g,mul_le_mul_of_nonneg_right l e.le,mul_le_mul_of_nonneg_right s e.le,
    mul_le_mul_of_nonneg_right j e.le,e]

def allowance (n : ℕ) := 5 * cost n + 5

theorem fitRoom {n : ℕ} (sizes : ∀ i, SmallRat2 n (real2 (C i)))
    (rot : ∀ i, SmallRat2 n (real2 (M i))) (x : R) {u : U}
    (h : Room A C u (extent A (real2 ∘ M) x)) :
    let y := extent A (real2 ∘ M) x + increment (cost n)
    Room A C u y ∧ 0 < y ∧ SmallRat (allowance n) y := by
  have s : SmallRat (cost n) (extent A (real2 ∘ M) x) :=
    ((rot x).1.sub (rot (A.along x)).1).abs.mono (by unfold cost;omega)
  have e : 0 < increment (cost n) := by unfold increment;positivity
  refine ⟨?_,add_pos_of_nonneg_of_pos (abs_nonneg _) e,?_⟩
  · intro a b d f ne
    obtain ⟨i,j,l,r,t⟩ := h a b d f ne
    exact ⟨i,j,l,r,enlarge s (limit_cost sizes _ _ _ _) t⟩
  exact (s.add (SmallRat.two.pow (4*cost n+4)).inv).mono (by unfold allowance;omega)

end VertexDecision.Universal.Compass
