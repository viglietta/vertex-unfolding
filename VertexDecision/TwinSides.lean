import VertexDecision.LinearTransfer
import VertexDecision.TwinVector

noncomputable section
namespace VertexDecision
open Flare
open scoped Classical

variable {s : Seeds} {n : ℕ}

namespace Sides

variable {I : Type}

def Split (L R : I → Prop) (X : I → V2) :=
  ∃ a : V2, ∃ c : ℝ, (∀ i, L i → 0 ≤ dot2 a (X i) - c ∧ (dot2 a (X i) = c → R i)) ∧
    ∀ i, R i → dot2 a (X i) - c ≤ 0 ∧ (dot2 a (X i) = c → L i)

abbrev Both (L R : I → Prop) := {i // L i} ⊕ {i // R i}

def which (L R : I → Prop) : Both L R → Bool
  | .inl i => decide (¬ R i)
  | .inr i => decide (¬ L i)

def col (L R : I → Prop) (X : I → V2) : Both L R → V3
  | .inl i => ((X i).1,(X i).2,-1)
  | .inr i => (-(X i).1,-(X i).2,1)

theorem iff_rows (L R : I → Prop) (X : I → V2) :
    Split L R X ↔ ∃ x y z : ℝ, ∀ i, let a := col L R X i
      if which L R i then 0 < a.1*x+a.2.1*y+a.2.2*z+0 else 0 ≤ a.1*x+a.2.1*y+a.2.2*z+0 := by
  constructor
  · rintro ⟨⟨x,y⟩,z,u,v⟩
    refine ⟨x,y,z,?_⟩
    rintro (i|i)
    · obtain ⟨p,q⟩ := u i i.property
      simp only [col,which,decide_eq_true_eq,dot2] at *
      split
      · next e => exact lt_of_le_of_ne (by linarith only [p]) (fun h => e (q (by linarith only [h])))
      · linarith only [p]
    · obtain ⟨p,q⟩ := v i i.property
      simp only [col,which,decide_eq_true_eq,dot2] at *
      split
      · next e => exact lt_of_le_of_ne (by linarith only [p]) (fun h => e (q (by linarith only [h])))
      · linarith only [p]
  rintro ⟨x,y,z,h⟩
  refine ⟨(x,y),z,?_,?_⟩
  · intro i p
    have k := h (.inl ⟨i,p⟩)
    simp only [which,col,decide_eq_true_eq,dot2] at k ⊢
    split at k
    · exact ⟨by linarith only [k],fun e => False.elim (by linarith only [k,e])⟩
    · exact ⟨by linarith only [k],fun _ => by tauto⟩
  · intro i p
    have k := h (.inr ⟨i,p⟩)
    simp only [which,col,decide_eq_true_eq,dot2] at k ⊢
    split at k
    · exact ⟨by linarith only [k],fun e => False.elim (by linarith only [k,e])⟩
    · exact ⟨by linarith only [k],fun _ => by tauto⟩

theorem Split.transfer [Finite I] {L R : I → Prop} {X Y : I → V2} (a : Split L R X)
    (t : ∀ i, Twin2 s n (X i) (Y i)) (h : Agrees s (1000*(n+1))) :
    Split L R Y := by
  have b (i) : Twin3 s n (col L R X i) (col L R Y i) := by
    rcases i with (i|i)
    · exact ⟨(t i).1,(t i).2,(Twin.one _).neg⟩
    · exact ⟨(t i).1.neg,(t i).2.neg,Twin.one _⟩
  exact (iff_rows ..).mpr (linear3 (which L R) (fun i => (b i).1) (fun i => (b i).2.1)
    (fun i => (b i).2.2) (fun _ => Twin.zero _) h ((iff_rows ..).mp a))

end Sides
end VertexDecision
