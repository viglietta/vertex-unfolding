import VertexDecision.RimBypass
import VertexDecision.RimPairs

noncomputable section
namespace VertexDecision.Rim
open Flare Relation DiskSection
open scoped Classical

variable {V F : Type} {uses : F → V → Prop} {adj : V → V → Prop}

theorem sphere_regular [Fintype F] [Fintype V] {face : F → V3 → Prop} {pos : V → V3}
    (h : PolyhedralSphere face pos uses adj) (x : V) : Regular (linkEdges uses adj x) := by
  have inc : VertexDecision.Topology.Incidence uses adj :=
    ⟨h.simple,h.both,h.twoSides,h.boundary,
      fun f g a b ne ab v w y z => (h.shared f g a b ne ab v w y z).1,h.closed,h.links⟩
  refine ⟨?_,?_,inc.link_degree x⟩
  · rintro (a|b) <;> exact id
  · rintro (a|b) (c|d) <;> exact id

def toEight (i : ℕ) : Fin 8 := if h : i < 8 then ⟨i,h⟩ else 0

theorem toEight_val (i : ℕ) (h : i < 8) : (toEight i).val = i := by simp [toEight,h]

variable (a : Fin 8 → F) (b : Fin 8 → V)

def seatChain (n : ℕ) : F ⊕ V :=
  if n % 2 = 0 then .inl (a (toEight (n/2))) else .inr (b (toEight (n/2+1)))

theorem seatChain_even (i : Fin 8) : seatChain a b (2*i.val) = .inl (a i) := by
  simp [seatChain,toEight,i.isLt]

theorem seatChain_not {d : F} (h : ∀ i, a i ≠ d) (n : ℕ) : seatChain a b n ≠ .inl d := by
  unfold seatChain
  split
  · exact fun e => h _ (Sum.inl.inj e)
  · simp

theorem seatChain_chain (ainj : Function.Injective a) (binj : Function.Injective b)
    {R : F ⊕ V → F ⊕ V → Prop}
    (adjacent : ∀ i j : Fin 8, i.val + 1 = j.val →
      R (.inl (a i)) (.inr (b j)) ∧ R (.inr (b j)) (.inl (a j))) :
    Chain R 14 (seatChain a b) := by
  constructor
  · intro i j hi hj h
    unfold seatChain at h
    split at h <;> split at h
    · have e := congrArg Fin.val (ainj (Sum.inl.inj h))
      rw [toEight_val _ (by omega),toEight_val _ (by omega)] at e
      omega
    · contradiction
    · contradiction
    · have e := congrArg Fin.val (binj (Sum.inr.inj h))
      rw [toEight_val _ (by omega),toEight_val _ (by omega)] at e
      omega
  · intro i hi
    have step := adjacent (toEight (i/2)) (toEight (i/2+1))
      (by rw [toEight_val _ (by omega),toEight_val _ (by omega)])
    unfold seatChain
    by_cases h : i % 2 = 0
    · rw [ite_eq_left h,ite_eq_right (show ¬(i+1)%2=0 by omega),show (i+1)/2 = i/2 by omega]
      exact step.1
    · rw [ite_eq_right h,ite_eq_left (show (i+1)%2=0 by omega),show (i+1)/2 = i/2+1 by omega]
      exact step.2

structure RimCycle (R : F ⊕ V → F ⊕ V → Prop) extends Tour R where
  room : 14 ≤ m
  start : ∀ i, i ≤ 14 → f i = seatChain a b i

namespace RimCycle
variable {a b} {R : F ⊕ V → F ⊕ V → Prop} (t : RimCycle a b R)

theorem first (i : Fin 8) : t.rank (.inl (a i)) = 2*i.val := by
  have z : 2*i.val ≤ 14 := by omega
  rw [← seatChain_even a b i,← t.start _ z,t.at_rank (z.trans t.room)]

theorem after {d : F} (h : ∀ i, a i ≠ d) : 14 < t.rank (.inl d) := by
  by_contra! n
  have l := n.trans t.room
  have hit : ∃ i, i ≤ t.m ∧ t.f i = .inl d := by
    by_contra e
    change t.toTour.rank _ ≤ _ at l
    simp [Tour.rank,e] at l
  have z : t.f (t.rank (.inl d)) = .inl d := by
    obtain ⟨i,hi,e⟩ := hit
    rw [← e,t.at_rank hi]
  rw [t.start _ n] at z
  exact seatChain_not a b h _ z

end RimCycle
end VertexDecision.Rim
