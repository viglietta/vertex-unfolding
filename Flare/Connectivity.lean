import Flare.Pattern
import Flare.Resilience
import Flare.SectionsDisk

noncomputable section

namespace Flare.Stack

open Relation Sections

variable {n : ℕ} (o : Order n) (c d : Slot n)

private def avoids (x y : Slot n) : Prop :=
  Adjoins o x y ∧ x ≠ c ∧ x ≠ d ∧ y ≠ c ∧ y ≠ d

private def exitEdge (a : Slot n) : Vertex n × Vertex n :=
  (a.1, neighbor a.1 (o a.1 (index a.2)))

private def blocked : Finset (Vertex n × Vertex n) :=
  {exitEdge o c, exitEdge o d}

private theorem few_blocked : (blocked o c d).card ≤ 2 := by
  exact Finset.card_le_two

private theorem port (x y : Vertex n) (h : ∃ i, neighbor x i = y)
    (safe : (x,y) ∉ blocked o c d) :
    ∃ k, rim k ∧ neighbor x (o x (index k)) = y ∧ (x,k) ≠ c ∧ (x,k) ≠ d := by
  obtain ⟨i,hi⟩ := h
  let k := tip ((o x).symm i)
  have e : neighbor x (o x (index k)) = y := by simpa [k] using hi
  have same : exitEdge o (x,k) = (x,y) := Prod.ext rfl e
  refine ⟨k, rim_tip _, e, ?_, ?_⟩
  · intro a
    apply safe
    rw [← same, a]
    exact Finset.mem_insert_self _ _
  · intro a
    apply safe
    rw [← same, a]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

private theorem inside_disk (v : Vertex n) (x y : Corner)
    (hx : (v,x) ≠ c) (hx' : (v,x) ≠ d) (hy : (v,y) ≠ c) (hy' : (v,y) ≠ d) :
    ReflTransGen (avoids o c d) (v,x) (v,y) := by
  let bad (k : Corner) := (v,k) = c ∨ (v,k) = d
  have few : ∀ a b z, bad a → bad b → bad z → a = b ∨ b = z ∨ a = z := by
    unfold bad
    grind
  refine ReflTransGen.lift (fun i => (v,i)) ?_ _ _
    (disk_connected bad few x y (not_or.mpr ⟨hx,hx'⟩) (not_or.mpr ⟨hy,hy'⟩))
  rintro i j ⟨a,b,e⟩
  exact ⟨Or.inl ⟨rfl,e⟩, (not_or.mp a).1, (not_or.mp a).2, not_or.mp b⟩

theorem reverse_edge (x y : Vertex n) (h : ∃ i, neighbor x i = y) :
    ∃ j, neighbor y j = x := neighbor_rev h

theorem three_connected (a b c d : Slot n) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    ReflTransGen (fun x y => Adjoins o x y ∧ x ≠ c ∧ x ≠ d ∧ y ≠ c ∧ y ≠ d) a b := by
  obtain ⟨v,p⟩ := a
  obtain ⟨w,q⟩ := b
  have path := resilient (blocked o c d) (few_blocked o c d) v w
  change ReflTransGen (avoids o c d) (v,p) (w,q)
  induction path generalizing q with
  | refl => exact inside_disk o c d v p q ac ad bc bd
  | @tail x y _ step ih =>
    obtain ⟨edge,xy,yx⟩ := step
    obtain ⟨i,ri,ei,ic,id⟩ := port o c d x y edge xy
    obtain ⟨j,rj,ej,jc,jd⟩ := port o c d y x (reverse_edge x y edge) yx
    have link : avoids o c d (x,i) (y,j) :=
      ⟨Or.inr ⟨ri,rj,ei,ej⟩,ic,id,jc,jd⟩
    exact ((ih i ic id).tail link).trans (inside_disk o c d y j q jc jd bc bd)

end Flare.Stack
