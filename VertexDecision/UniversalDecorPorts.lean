import VertexDecision.UniversalDecorTree
import VertexDecision.UniversalRunKit

noncomputable section
namespace VertexDecision.Universal.Decor
open Flare Cap Relation
open Trace.Build
open VertexDecision.Array (Equation)
open scoped Classical

variable {F G : Type} {D : Board F} {d : ℕ}

open Tilt

abbrev Port (D : Board F) := (Key D × Bool) ⊕ (Weld D × Bool)
abbrev End (D : Board F) (d : ℕ) := Edge D d ⊕ Edge D d
abbrev LocalEnd (d : ℕ) := Stock.Tie d ⊕ Stock.Tie d

def owner (flip : Weld D → Bool) : Port D → F
  | .inl k => (Exclusive.incidence D.pins k).1
  | .inr (w,_) => main flip w false

def last (d : ℕ) : Fin (d+3) := ⟨d+2,by omega⟩

def portEnd (d : ℕ) : Port D → End D d
  | .inl (i,true) => .inl (.inl i)
  | .inl (i,false) => .inr (.inl i)
  | .inr (w,b) => .inr (.inr (w,b,last d))

def joint (L : ℚ) (p : Port D → V2) : End D d → V2
  | .inl (.inl i) => p (.inl (i,true))
  | .inr (.inl i) => p (.inl (i,false))
  | .inl (.inr (_,k)) => real2 (Stock.outgoing L d (some k))
  | .inr (.inr (w,k)) => if k.2 = last d then p (.inr (w,k.1))
      else real2 (Stock.incoming L d (some k))

def localEnd (a : Sound D) (w : Weld D) : LocalEnd d → End D d :=
  Sum.map (tie a w) (tie a w)

theorem ports (d : ℕ) (flip : Weld D → Bool) (k : Port D) :
    (graph d flip).endAt (portEnd d k) = .inl (owner flip k) := by
  rcases k with ⟨i,_|_⟩|⟨w,b⟩
  · rfl
  · rfl
  change copy flip w (Stock.node d b ((last d).val+1)) = .inl (main flip w false)
  rw [Stock.node,dite_eq_right (by simp [last])]
  rfl

theorem port_joint (L : ℚ) (p : Port D → V2) (d : ℕ) (k : Port D) :
    joint L p (portEnd d k) = p k := by
  rcases k with ⟨i,_|_⟩|⟨w,b⟩
  · rfl
  · rfl
  simp [portEnd,joint]

theorem kinds (a : Sound D) (L : ℚ) (flip : Weld D → Bool) (p : Port D → V2) (e : End D d) :
    (∃ k : Port D, e = portEnd d k) ∨
    ∃ (w : Weld D) (r : LocalEnd d) (i : Stock.Arm d),
      e = localEnd a w r ∧ (Stock.graph d).endAt r = .inr i ∧
      (graph d flip).endAt e = .inr (w,i) ∧ joint L p e = real2 (Stock.endpoint L d r) := by
  rcases e with (k|⟨w,i⟩)|(k|⟨w,b,j⟩)
  · exact .inl ⟨.inl (k,true),rfl⟩
  · exact .inr ⟨w,.inl (some i),i,rfl,rfl,rfl,rfl⟩
  · exact .inl ⟨.inl (k,false),rfl⟩
  by_cases x : j = last d
  · subst j
    exact .inl ⟨.inr (w,b),rfl⟩
  have q : j.val+1 < d+3 := by
    have n : j.val ≠ d+2 := fun e => x (Fin.ext e)
    omega
  let i : Stock.Arm d := (b,⟨j.val+1,q⟩)
  have eq : Stock.node d b (j.val+1) = .inr i := dite_eq_left q
  refine .inr ⟨w,.inr (some (b,j)),i,rfl,eq,?_,?_⟩
  · exact congrArg (copy flip w) eq
  rw [joint,ite_eq_right x]
  rfl

end VertexDecision.Universal.Decor
