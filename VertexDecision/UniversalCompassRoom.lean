import VertexDecision.UniversalCompassPhase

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

def ratio (a b : P2) : ℚ := ((a.1*b.2-a.2*b.1)^2)/(a.1*a.1+a.2*a.2)
def limit (C : R → P2) (x y i j : R) := ratio (C x-C y) (C i-C j)

theorem limit_eq (C : R → P2) (x y i j : R) :
    (limit C x y i j : ℝ) = area (real2 (C x)-real2 (C y)) (real2 (C i)-real2 (C j)) := by
  simp [limit,ratio,area,real2,Plane.det,sq2,dot2]

theorem limit_pos (C : R → P2) (x y i j : R) : 0 ≤ (limit C x y i j : ℝ) := by
  rw [limit_eq]
  exact div_nonneg (sq_nonneg _) (Plane.sq_nonneg _)

def cost (n : ℕ) := 32*(n+1)

theorem limit_cost {n : ℕ} (h : ∀ x, SmallRat2 n (real2 (C x))) (x y i j : R) :
    SmallRat (cost n) (limit C x y i j : ℝ) := by
  rw [limit_eq]
  let a := (h x).1.sub (h y).1
  let b := (h x).2.sub (h y).2
  let c := (h i).1.sub (h j).1
  let d := (h i).2.sub (h j).2
  exact ((((a.mul d).sub (b.mul c)).pow 2).div ((a.mul a).add (b.mul b))).mono
    (by unfold cost; omega)

theorem limit_same (h : A.ConvexRows (real2 ∘ C)) (g : A.ConvexRows (real2 ∘ M))
    (m : A.Same C M) {v : U} {x y i j : R} (a : A.owner x = v) (b : A.owner y = v)
    (c : A.owner i = v) (d : A.owner j = v) :
    (limit C x y i j : ℝ) = (limit M x y i j : ℝ) := by
  subst v
  obtain ⟨s,t,k⟩ := match_face h g m x
  rw [limit_eq,limit_eq,←k x y rfl b,←k i j c d,area,area,spin_norm]
  have det (p q : V2) : Plane.det (spin t p) (spin t q) = Plane.det p q := by
    have unit : cosine t ^ 2 + Tilt.scale t ^ 2 = 1 := by
      simpa [spin,sq2,dot2,←sq] using spin_norm t (1,0)
    simp only [Plane.det,spin]
    linear_combination -(p.2*q.1-p.1*q.2)*unit
  rw [det]
  cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true,Plane.det,sq2,dot2,Prod.fst_neg,Prod.snd_neg,neg_mul,mul_neg,neg_neg]

def Room (A : Pins U K R) (C : R → P2) (v : U) (r : ℝ) :=
  ∀ x y, A.owner x = v → A.owner y = v → x ≠ y →
    ∃ i j, A.owner i = v ∧ A.owner j = v ∧ r^2 < limit C x y i j

theorem necessary (g : A.ConvexRows (real2 ∘ C)) (t : Prototype P M w)
    (m : A.Same C M) (v : U) : Room A C v (w v) := by
  intro x y a b ne
  obtain ⟨_,⟨i,c,rfl⟩,_,⟨j,d,rfl⟩,e⟩ := check (t.width v).2 (t.width v).1.le
    _ ⟨x,a,rfl⟩ _ ⟨y,b,rfl⟩ (t.faces.injective _ _ (a.trans b.symm) ne)
  refine ⟨i,j,c,d,?_⟩
  rw [limit_same g t.faces m a b c d,limit_eq]
  exact e

theorem sufficient [Fintype R] (P : A.Ancestry)
    (h : A.ConvexRows (real2 ∘ C)) (g : A.ConvexRows (real2 ∘ M))
    (m : A.Same C M) {v : U} {r : ℝ} (room : Room A C v r) (p : 0 < r) :
    ExceedsWidth (A.nominal M v) r := by
  have fin : (A.nominal M v).Finite :=
    (Set.finite_range (real2 ∘ M)).subset (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩)
  let x := P.entry v
  have hx : A.owner x = v := P.host v
  have a : A.owner (A.along x) = v := (A.stays x).trans hx
  refine wide _ fin ⟨_,⟨_,a,rfl⟩,_,⟨_,hx,rfl⟩,g.injective _ _ (A.stays x)
    (A.plates.next_ne x)⟩ ?_ p.le
  rintro _ ⟨i,e,rfl⟩ _ ⟨j,f,rfl⟩ ne
  obtain ⟨k,l,u,t,z⟩ := room i j e f (fun b => ne (by rw [b]))
  rw [limit_same h g m e f u t,limit_eq] at z
  exact ⟨_,⟨k,u,rfl⟩,_,⟨l,t,rfl⟩,z⟩

end VertexDecision.Universal.Compass
