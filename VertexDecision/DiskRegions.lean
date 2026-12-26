import VertexDecision.Cap
import Mathlib.Data.Set.Card

noncomputable section
namespace VertexDecision.Cap.Links
open Relation
open scoped Classical

abbrev End (E : Type) := E × Bool

variable {D E : Type} (G : Links D E)
def port (u : End E) : D := if u.2 then G.right u.1 else G.left u.1
def opp (u : End E) : End E := (u.1,!u.2)
@[simp] theorem opp_opp (u : End E) : opp (opp u) = u := by simp [opp]
@[simp] theorem opp_edge (u : End E) : (opp u).1 = u.1 := rfl

def region (u : End E) : Set D := {d | ReflTransGen (G.erase u.1).Adj (G.port u) d}
def exit (u v : End E) := G.port u = G.port v ∧ u.1 ≠ v.1

theorem here (u : End E) : G.port u ∈ G.region u := ReflTransGen.refl

theorem jump (v : End E) {e : E} (ne : v.1 ≠ e) :
    (G.erase e).Adj (G.port v) (G.port (opp v)) := by
  refine ⟨⟨v.1,ne⟩,?_⟩
  rcases v with ⟨v,a⟩
  cases a
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

theorem same (u v : End E) (ne : v.1 ≠ u.1) :
    G.port v ∈ G.region u ↔ G.port (opp v) ∈ G.region u :=
  ⟨fun p => ReflTransGen.tail p (G.jump v ne),
    fun p => ReflTransGen.tail p (by simpa using G.jump (opp v) ne)⟩

variable {G} (tree : G.Tree)
include tree

theorem opposite (u : End E) (d : D) : d ∈ G.region u ↔ d ∉ G.region (opp u) := by
  rcases u with ⟨e,b⟩
  cases b
  · exact G.branches tree e d
  · exact (not_iff_comm.mp (G.branches tree e d).symm).symm

theorem no_loop (u : End E) : G.port u ≠ G.port (opp u) := by
  intro eq
  exact (opposite tree u _).mp (G.here u) (eq.symm ▸ G.here (opp u))

theorem sameEnd {u v : End E} (edge : u.1 = v.1) (p : G.port u = G.port v) : u = v := by
  rcases u with ⟨e,b⟩
  rcases v with ⟨j,a⟩
  change e = j at edge
  subst j
  cases a <;> cases b <;> first | rfl | exact (no_loop tree (e,false) p).elim |
    exact (no_loop tree (e,true) p).elim

theorem other_out {u v : End E} (e : G.exit u v) :
    G.port u ∉ G.region (opp v) :=
  (opposite tree v _).mp (e.1.symm ▸ G.here v)

theorem child_sub {u v : End E} (e : G.exit u v) :
    G.region (opp v) ⊆ G.region u := by
  intro x h
  change ReflTransGen (G.erase (opp v).1).Adj _ x at h
  induction h with
  | refl => exact (G.same u v e.2.symm).mp (e.1 ▸ G.here u)
  | @tail a b path step ih =>
    obtain ⟨⟨j,ne⟩,ends⟩ := step
    by_cases eq : j = u.1
    · subst j
      have k : a ∈ G.region v := by
        have r : G.port u ∈ G.region v := e.1.symm ▸ G.here v
        have t := (G.same v u e.2).mp r
        change (G.left u.1 = a ∧ G.right u.1 = b) ∨
          (G.left u.1 = b ∧ G.right u.1 = a) at ends
        rcases u with ⟨i,w⟩
        cases w <;> rcases ends with ⟨rfl,_⟩|⟨_,rfl⟩ <;> first | exact r | exact t
      exact ((opposite tree v a).mp k path).elim
    · exact ReflTransGen.tail ih ⟨⟨j,eq⟩,ends⟩

theorem child_smaller [Finite D] {u v : End E} (e : G.exit u v) :
    (G.region (opp v)).ncard < (G.region u).ncard :=
  Set.ncard_lt_ncard ⟨child_sub tree e,fun k => other_out tree e (k (G.here u))⟩

theorem children_unique {u v w : End E} (e : G.exit u v) (f : G.exit u w)
    {x : D} (a : x ∈ G.region (opp v)) (b : x ∈ G.region (opp w)) : v = w := by
  have eq := e.1.symm.trans f.1
  by_cases same : v.1 = w.1
  · exact sameEnd tree same eq
  · exact ((opposite tree v x).mp (child_sub tree (u := v) (v := w) ⟨eq,same⟩ b) a).elim

theorem children_cover (u : End E) {d : D} (x : d ∈ G.region u) :
    G.port u = d ∨ ∃ v, G.exit u v ∧ d ∈ G.region (opp v) := by
  change ReflTransGen (G.erase u.1).Adj _ d at x
  induction x with
  | refl => exact .inl rfl
  | @tail a b path step ih =>
    obtain ⟨⟨i,n⟩,s⟩ := step
    change (G.left i = a ∧ G.right i = b) ∨ (G.left i = b ∧ G.right i = a) at s
    rcases ih with rfl|⟨v,e,k⟩
    · rcases s with ⟨p,rfl⟩|⟨rfl,p⟩
      · exact .inr ⟨(i,false),⟨p.symm,n.symm⟩,G.here _⟩
      · exact .inr ⟨(i,true),⟨p.symm,n.symm⟩,G.here _⟩
    · by_cases eq : i = v.1
      · subst i
        have t : G.port v = a ∨ G.port v = b := by
          unfold port
          split <;> grind
        rcases t with rfl|p
        · exact (other_out tree e (e.1.symm ▸ k)).elim
        · exact .inl (e.1.trans p)
      · exact .inr ⟨v,e,ReflTransGen.tail k ⟨⟨i,eq⟩,s⟩⟩

end VertexDecision.Cap.Links
