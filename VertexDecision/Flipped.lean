import VertexDecision.DiagonalFlip

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Slice
open scoped Classical

variable {V T P : Type} (L : Outline V T P)

def mirror (s : Side T) : Set (Atom V T) := {L.footAtom s,highAtom V s,highAtom V (L.mate s)}

def swapAt (s : Side T) (i : Fin 3) := i = 0 ∧ L.mate s ≠ s

def flippedCell (s : Side T) (i : Fin 3) := if L.swapAt s i then L.mirror s else L.arc s i

variable {L} {low : V → V2} {h : Side T → V2} {s j : Side T}
local notation "Y" => lay low h

theorem reverse_foot (e : L.mate s ≠ s) : L.footAtom (L.mate s) = L.footAtom (turn s) :=
  congrArg Sum.inl (L.ends _ e)

theorem reverse_end (e : L.mate s ≠ s) : L.footAtom (turn (L.mate s)) = L.footAtom s := by
  rw [← reverse_foot (L.mate_free e),L.reverse]

theorem RingPlan.quad (good : L.RingPlan low h) (e : L.mate s ≠ s) :
    Quad Y (L.footAtom s) (L.footAtom (turn s)) (highAtom V s) (highAtom V (L.mate s)) := by
  refine ⟨?_,?_,good.toHubs.flip e,?_⟩
  · rw [Cell.rotate,Cell.rotate]; exact (good.inner s).1.1
  · rw [← reverse_foot e,← reverse_end e,Cell.rotate,Cell.rotate]
    exact (good.inner (L.mate s)).1.1
  · rw [← reverse_foot e]
    have y := good.toHubs.flip (L.mate_free e)
    rw [L.reverse] at y
    exact y

theorem RingPlan.replace (good : L.RingPlan low h) (e : L.mate s ≠ s)
    {P' : Set (Atom V T)} (p : Meet Y (L.arm s) P') (q : Meet Y (L.arm (L.mate s)) P')
    (no : ¬(L.footAtom s ∈ P' ∧ L.footAtom (turn s) ∈ P')) :
    Meet Y (L.mirror s) P' := by
  unfold arm at q
  rw [reverse_foot e,reverse_end e] at q
  exact (good.quad e).replace p q no

theorem mirror_one : ¬(L.footAtom s ∈ L.mirror j ∧ L.footAtom (turn s) ∈ L.mirror j) := by
  simp only [mirror,footAtom,highAtom,Set.mem_insert_iff,Set.mem_singleton_iff,Sum.inl.injEq,
    reduceCtorEq,or_false]
  exact fun k => (L.block_ne s).1 (k.1.trans k.2.symm)

theorem Simple.exclusive (simple : L.Simple) {k : Fin 3}
    (n : L.footAtom s ∈ L.arc j k ∧ L.footAtom (turn s) ∈ L.arc j k) :
    k = 0 ∧ (j = s ∨ j = L.mate s) := by
  have d := (L.block_ne s).1
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) k with rfl|rfl|rfl <;>
    simp only [arc,arm,wedge,eye,footAtom,highAtom,Set.mem_insert_iff,
      Set.mem_singleton_iff,Sum.inl.injEq,reduceCtorEq,or_false] at n
  · refine ⟨rfl,?_⟩
    rcases n with ⟨a|a,b|b⟩
    · exact (d (a.trans b.symm)).elim
    · exact .inl (simple.direct _ _ a b).symm
    · exact .inr (simple.opposite _ _ a b).symm
    · exact (d (a.trans b.symm)).elim
  · exact (d (n.1.trans n.2.symm)).elim
  · exact n.1.elim

namespace RingPlan
variable (good : L.RingPlan low h) (simple : L.Simple) (plan : L.LowMesh low)
include good simple plan

theorem lone (e : L.mate s ≠ s) (k : Fin 3) (fixed : ¬L.swapAt j k) :
    Meet Y (L.mirror s) (L.arc j k) := by
  refine good.replace e (good.meet simple plan s j 0 k) (good.meet simple plan (L.mate s) j 0 k) ?_
  intro n
  obtain ⟨p,a|a⟩ := simple.exclusive n
  · subst j
    exact fixed ⟨p,e⟩
  · subst j
    exact fixed ⟨p,L.mate_free e⟩

theorem twin (e : L.mate s ≠ s) (d : L.mate j ≠ j) : Meet Y (L.mirror s) (L.mirror j) := by
  by_cases a : s = j
  · subst j; exact Meet.refl _ _
  by_cases b : L.mate s = j
  · subst j
    unfold mirror
    rw [reverse_foot e,L.reverse]
    exact (good.quad e).both
  apply good.replace e _ _ mirror_one
  · apply Meet.symm
    refine good.replace d (good.meet simple plan j s 0 0)
      (good.meet simple plan (L.mate j) s 0 0) ?_
    intro n
    rcases (simple.exclusive (k := 0) n).2 with eq|eq
    · exact a eq
    · exact b (by rw [eq,L.reverse])
  · apply Meet.symm
    refine good.replace d (good.meet simple plan j (L.mate s) 0 0)
      (good.meet simple plan (L.mate j) (L.mate s) 0 0) ?_
    intro n
    rcases (simple.exclusive (k := 0) n).2 with eq|eq
    · exact b eq
    · exact a (L.reverse.injective eq)

theorem swapped (s j : Side T) (i k : Fin 3) : Meet Y (L.flippedCell s i) (L.flippedCell j k) := by
  unfold flippedCell
  split <;> split
  · next a b => exact good.twin simple plan a.2 b.2
  · next a b => exact good.lone simple plan a.2 _ b
  · next a b => exact (good.lone simple plan b.2 _ a).symm
  · exact good.meet simple plan s j i k

omit simple plan in
theorem flippedCell_proper (s : Side T) (i : Fin 3) : Proper Y (L.flippedCell s i) := by
  unfold flippedCell
  split
  · next e =>
    refine ⟨_,_,_,rfl,?_⟩
    rw [Slice.reverse]
    exact neg_ne_zero.mpr (good.quad e.2).left.ne'
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl|rfl|rfl
  · refine ⟨_,_,_,rfl,?_⟩
    rw [Cell.rotate,Cell.rotate]
    exact (good.inner s).1.1.ne'
  · exact ⟨_,_,_,rfl,(good.sector s).ne'⟩
  · exact ⟨_,_,_,rfl,(good.inside s).ne'⟩

end RingPlan
end VertexDecision.Cap.Outline
