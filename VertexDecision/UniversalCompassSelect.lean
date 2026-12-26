import VertexDecision.UniversalCompassOptions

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

def pool (l : List R) (n : ℕ) (C : R → P2) :=
  (candidates l).map (direction n C)

def wins (P : A.Ancestry) (C : R → P2) (v : U) (q : Bool × ℚ) : Bool :=
  decide (Local P C v (real2 ∘ imageAt C q))

def pick (l : List R) (n : ℕ) (P : A.Ancestry) (C : R → P2) (v : U) :=
  ((pool l n C).find? (wins P C v)).getD (false,0)

def result (l : List R) (n : ℕ) (P : A.Ancestry) (C : R → P2) (x : R) :=
  imageAt C (pick l n P C (A.owner x)) x

variable {l : List R} {n : ℕ}

theorem kept (C : R → P2) (l : List R) (n : ℕ) (P : A.Ancestry) :
    A.Same C (result l n P C) := by
  intro x y e
  simp only [result,e,imageAt,spin_cast,spin_isometry]
  cases (pick l n P C (A.owner y)).1 <;> simp [signed,sq2,dot2,real2]; ring

theorem turned (h : A.ConvexRows (real2 ∘ C)) (l : List R) (n : ℕ) (P : A.Ancestry) :
    A.ConvexRows (real2 ∘ result l n P C) := by
  intro x y e d f
  simp only [Function.comp_apply,result,A.stays,e,imageAt,spin_cast,spin_turn]
  have g := h x y e d f
  cases (pick l n P C (A.owner y)).1
  · exact g
  convert g using 1
  simp [signed,real2,Cell.turn,Plane.det]
  ring

theorem selected [Fintype R] [Fintype U] (all : ∀ i, i ∈ l)
    (sizes : ∀ x, SmallRat2 n (real2 (C x))) (h : A.ConvexRows (real2 ∘ C))
    (root : P.root = A.owner A.root) (a : Prototype P M w) (s : A.Same C M) (v : U) :
    Local P C v (real2 ∘ result l n P C) := by
  obtain ⟨Z,t,d,m,g⟩ := a.angled root
  have t0 : A.Same C Z := fun x y e => (m x y e).trans (s x y e)
  obtain ⟨k,r⟩ := attainable sizes h t t0 d g v
  have ok : Local P C v (real2 ∘ imageAt C (pick l n P C v)) := by
    unfold pick
    cases f : (pool l n C).find? (wins P C v) with
    | none =>
      have b := List.find?_eq_none.mp f (direction n C k) (List.mem_map.mpr ⟨k,covered all k,rfl⟩)
      exact (b (decide_eq_true r)).elim
    | some q =>
      have win := List.find?_some f
      unfold wins at win
      exact of_decide_eq_true win
  exact ok.agree fun x y i j => by simp only [Function.comp_apply,result,i,j]

end VertexDecision.Universal.Compass
