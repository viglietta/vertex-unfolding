import VertexDecision.DiskRegions
import VertexDecision.DiskTree
import VertexDecision.DiskMap
import Mathlib.Data.Fin.SuccPred
import Mathlib.SetTheory.Cardinal.NatCard

noncomputable section
namespace VertexDecision.Branches
open Flare Cap Cap.Links DiskSection
open scoped Classical

variable {D E : Type}

structure Dock (D E : Type) where
  G : Links D E
  tree : G.Tree
  s : E
  slot : End E → Index
  injective : Function.Injective (fun u => (G.port u,slot u))

namespace Dock
variable (m : Dock D E)
def out (u : End E) (i : Fin 27) : Index := (m.slot u).succAbove i
def branch (u : End E) (i : Fin 27) : Set D :=
  {d | ∃ v, m.G.exit u v ∧ m.slot v = m.out u i ∧ d ∈ m.G.region (opp v)}

def away (u : End E) :=
  ∀ v, v.1 = m.s → m.G.port v ∈ m.G.region u → v = u

theorem root (a : Bool) : m.away (m.s,a) := by
  rintro ⟨e,b⟩ rfl h
  cases b <;> cases a <;> try rfl
  · exact ((opposite m.tree (m.s,true) _).mp h (m.G.here (m.s,false))).elim
  · exact ((opposite m.tree (m.s,false) _).mp h (m.G.here (m.s,true))).elim

theorem next_away {u v : End E} (a : m.away u) (e : m.G.exit u v) :
    v.1 ≠ m.s ∧ m.away (opp v) := by
  constructor
  · intro eq
    exact e.2 (congrArg Prod.fst (a v eq (e.1 ▸ m.G.here u)).symm)
  · intro w h k
    have z := a w h (child_sub m.tree e k)
    subst w
    exact (other_out m.tree e k).elim

theorem out_slot {u v : End E} (e : m.G.exit u v) :
    ∃ i, m.slot v = m.out u i := by
  have ne : m.slot v ≠ m.slot u :=
    fun h => e.2 (congrArg Prod.fst (m.injective (Prod.ext e.1 h.symm)))
  obtain ⟨i,h⟩ := Fin.exists_succAbove_eq ne
  exact ⟨i,h.symm⟩

theorem branch_eq {u v : End E} {i : Fin 27} (e : m.G.exit u v)
    (a : m.slot v = m.out u i) : m.branch u i = m.G.region (opp v) := by
  ext d
  constructor
  · rintro ⟨w,k,p,h⟩
    have eq := m.injective (show (m.G.port w,m.slot w) = (m.G.port v,m.slot v)
      from Prod.ext (k.1.symm.trans e.1) (p.trans a.symm))
    exact eq ▸ h
  · exact fun h => ⟨v,e,a,h⟩

theorem branch_sub {u : End E} {i : Fin 27} {d : D} (h : d ∈ m.branch u i) :
    d ∈ m.G.region u ∧ m.G.port u ≠ d := by
  obtain ⟨v,e,_,p⟩ := h
  exact ⟨child_sub m.tree e p,fun k => other_out m.tree e (k.symm ▸ p)⟩

theorem branch_uniq {u : End E} {i j : Fin 27} {d : D}
    (a : d ∈ m.branch u i) (b : d ∈ m.branch u j) : i = j := by
  obtain ⟨v,e,s,t⟩ := a
  obtain ⟨w,k,p,r⟩ := b
  have vw := children_unique m.tree e k t r
  subst w
  exact Fin.succAbove_right_injective (s.symm.trans p)

theorem branch_cover {u : End E} {d : D} (h : d ∈ m.G.region u) (ne : m.G.port u ≠ d) :
    ∃ i, d ∈ m.branch u i := by
  obtain ⟨v,e,k⟩ := (children_cover m.tree u h).resolve_left ne
  obtain ⟨i,a⟩ := m.out_slot e
  exact ⟨i,v,e,a,k⟩

theorem branch_bound [Fintype D] (u : End E) :
    (∑ i, (m.branch u i).ncard) + 1 ≤ (m.G.region u).ncard := by
  let I := Σ i, m.branch u i
  let f : Option I → m.G.region u
    | none => ⟨_,m.G.here u⟩
    | some ⟨_,x⟩ => ⟨_,(m.branch_sub x.property).1⟩
  have inj : Function.Injective f := by
    rintro (_|⟨i,x⟩) (_|⟨j,y⟩) e
    · rfl
    · exact ((m.branch_sub y.property).2 (congrArg Subtype.val e)).elim
    · exact ((m.branch_sub x.property).2 (congrArg Subtype.val e.symm)).elim
    · have xy : x.val = y.val := congrArg Subtype.val e
      have ij := m.branch_uniq x.property (show x.val ∈ m.branch u j by rw [xy]; exact y.property)
      subst j
      rw [Subtype.ext xy]
  have bound := Nat.card_le_card_of_injective f inj
  rw [Finite.card_option] at bound
  unfold I at bound
  rw [Nat.card_sigma] at bound
  exact bound

end Dock
end VertexDecision.Branches
