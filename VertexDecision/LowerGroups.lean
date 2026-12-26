import VertexDecision.LowSector
import VertexDecision.LowStability

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Plane Slice
open Plates hiding ground low

variable {U K R : Type} (A : Pins U K R)

abbrev Yard := A.Bottom ⊕ Belt R ⊕ Belt R × Bool × Bool

namespace Yard
abbrev ground (b : A.Bottom) : A.Yard := .inl b
abbrev low (v : Belt R) : A.Yard := .inr (.inl v)
abbrev extra (v : Belt R) (b i : Bool) : A.Yard := .inr (.inr (v,b,i))
end Yard

open Yard

def board (u : U) : Set A.Yard := {z | ∃ b, A.plates.uses u b ∧ ground A b = z}
def rod (v : Belt R) : Set A.Yard := {z |
  z = low A v ∨ z = low A (A.plates.march v) ∨ ∃ b i, z = extra A v b i}
def panel (v : Belt R) : Set A.Yard := {z |
  z = ground A (A.plates.ground v) ∨ z = ground A (A.plates.ground (A.plates.march v)) ∨ z ∈ A.rod v}
def group (u : U) : Set A.Yard := {z | z ∈ A.board u ∨ ∃ x, A.owner x = u ∧ z ∈ A.rod (x,0)}
def region : U ⊕ Belt R → Set A.Yard := Sum.elim A.board A.panel
def turnAround (Y : A.Yard → V2) (o : A.Bottom) (z : Token R) (S : Set A.Yard) :=
  Wedge Y (ground A o) (low A (A.plates.low z)) (low A (A.plates.low (A.plates.proceed z))) S

def groupOf (f : U ⊕ Belt R) : U ⊕ Belt R :=
  match f with
  | .inl u => .inl u
  | .inr v => if v.2 = 0 then .inl (A.owner v.1) else .inr v

theorem in_group {u : U} {f : U ⊕ Belt R} (e : A.groupOf f = .inl u) :
    A.region f ⊆ A.group u := by
  rcases f with x|⟨x,i⟩
  · cases e
    exact fun _ h => .inl h
  · by_cases h : i = 0
    · subst i
      have hu : A.owner x = u := Sum.inl.inj e
      subst u
      rintro z (rfl|rfl|t)
      · exact .inl ⟨_,A.plates.seen x,rfl⟩
      · exact .inl ⟨_,A.plates.next_use x,rfl⟩
      · exact .inr ⟨x,rfl,t⟩
    · simp [groupOf,h] at e

theorem in_corner {v : Belt R} {f : U ⊕ Belt R} (e : A.groupOf f = .inr v) :
    f = .inr v ∧ v.2 ≠ 0 := by
  rcases f with x|⟨x,i⟩
  · cases e
  · by_cases h : i=0
    · simp [groupOf,h] at e
    · have k : (x,i) = v := by simpa [groupOf,h] using e
      subst v
      exact ⟨rfl,h⟩

theorem key_corner (v : Belt R) (h : v.2 ≠ 0) :
    A.plates.loc (onBelt v) = .inr (A.plates.ground v) := by
  obtain ⟨x,i⟩ := v
  rcases phases i with rfl|rfl|rfl|rfl <;> first | rfl | exact (h rfl).elim

structure Cluster (Y : A.Yard → V2) : Prop where
  different : ∀ u v, u ≠ v → Separate Y (A.group u) (A.group v)
  absent : ∀ u v, v.2 ≠ 0 → ¬A.plates.uses u (A.plates.ground v) →
    Separate Y (A.group u) (A.panel v)
  remote : ∀ v w : Belt R, v.2 ≠ 0 → w.2 ≠ 0 → A.plates.ground v ≠ A.plates.ground w →
    Separate Y (A.panel v) (A.panel w)
  strips : ∀ u f g, A.groupOf f = .inl u → A.groupOf g = .inl u → f ≠ g →
    Separate Y (A.region f) (A.region g)
  arms : ∀ x, A.turnAround Y (A.point (A.along x)) (x,5) (A.group (A.owner x))
  rays : ∀ v, v.2 ≠ 0 → A.turnAround Y (A.plates.ground v) (onBelt v) (A.panel v)
  corners : A.StrictBlocks (fun v => Y (low A v))

variable {A} {Y : A.Yard → V2} (g : A.Cluster Y)

namespace Cluster
include g

omit g in
theorem adjacent (corners : A.StrictBlocks (fun v => Y (low A v))) {o : A.Bottom} {z w : Token R} {S T : Set A.Yard}
    (a : A.plates.loc z = .inr o) (b : A.plates.loc w = .inr o)
    (ne : z ≠ w) (p : A.turnAround Y o z S) (q : A.turnAround Y o w T) :
    Separate Y S T := by
  have rule (i j : Token R) (e : A.plates.loc i = A.plates.loc j) (n : i ≠ j) :
      (low A (A.plates.low j) = low A (A.plates.low (A.plates.proceed i)) ∨
       0 < Cell.turn (Y (low A (A.plates.low i)))
         (Y (low A (A.plates.low (A.plates.proceed i)))) (Y (low A (A.plates.low j)))) ∧
      (low A (A.plates.low (A.plates.proceed j)) = low A (A.plates.low i) ∨
       0 < Cell.turn (Y (low A (A.plates.low i)))
         (Y (low A (A.plates.low (A.plates.proceed i))))
         (Y (low A (A.plates.low (A.plates.proceed j))))) := by
    constructor
    · by_cases h : j = A.plates.proceed i
      · exact .inl (by rw [h])
      exact .inr (corners _ _ e n.symm h)
    · by_cases h : A.plates.proceed j = i
      · exact .inl (by rw [h])
      exact .inr (corners _ _ (e.trans (A.plates.loc_same _).symm) h
        (A.plates.proceed.injective.ne n.symm))
  have k := rule z w (a.trans b.symm) ne
  have l := rule w z (b.trans a.symm) ne.symm
  exact Wedge.disjoint p q k.1 k.2 l.1 l.2

theorem around (u : U) (v : Belt R) (h : v.2 ≠ 0) : Separate Y (A.group u) (A.panel v) := by
  by_cases e : A.plates.uses u (A.plates.ground v)
  · obtain ⟨x,rfl,eq⟩ := e
    let y := A.along.symm x
    have k : A.owner y = A.owner x := A.plates.previous x
    have w := g.arms y
    rw [k,show A.point (A.along y) = A.plates.ground v by
      rw [show A.along y=x from A.along.apply_symm_apply _]; exact eq] at w
    have l : A.plates.loc (y,5) = .inr (A.plates.ground v) :=
      congrArg Sum.inr ((congrArg _ (A.along.apply_symm_apply x)).trans eq)
    apply adjacent g.corners l (A.key_corner v h) _ w (g.rays v h)
    exact fun n => (show (5:ℕ) ≠ v.2.val by omega) (congrArg (fun z => z.2.val) n)
  · exact g.absent u v h e

theorem transitions (v w : Belt R) (h : v.2 ≠ 0) (k : w.2 ≠ 0) (ne : v ≠ w) :
    Separate Y (A.panel v) (A.panel w) := by
  by_cases e : A.plates.ground v = A.plates.ground w
  · have p := g.rays v h
    rw [e] at p
    exact adjacent g.corners ((A.key_corner v h).trans (congrArg _ e)) (A.key_corner w k)
      (fun n => ne ((A.plates.low_belt _).symm.trans
        ((congrArg A.plates.low n).trans (A.plates.low_belt _)))) p (g.rays w k)
  · exact g.remote _ _ h k e

theorem split (f j : U ⊕ Belt R) (e : f ≠ j) :
    Separate Y (A.region f) (A.region j) := by
  constructor
  intro P Q p q
  cases a : A.groupOf f with
  | inl u =>
    cases b : A.groupOf j with
    | inl v =>
      by_cases t : u=v
      · subst v
        exact (g.strips _ _ _ a b e).piece p q
      · exact (g.different u v t).piece (p.trans (A.in_group a)) (q.trans (A.in_group b))
    | inr w =>
      obtain ⟨rfl,h⟩ := A.in_corner b
      exact (g.around _ _ h).piece (p.trans (A.in_group a)) q
  | inr v =>
    obtain ⟨rfl,h⟩ := A.in_corner a
    cases b : A.groupOf j with
    | inl u => exact (g.around _ _ h).symm.piece p (q.trans (A.in_group b))
    | inr w =>
      obtain ⟨rfl,k⟩ := A.in_corner b
      exact (g.transitions _ _ h k (fun t => e (congrArg _ t))).piece p q

theorem meet (f j : U ⊕ Belt R) : Meet Y (A.region f) (A.region j) := by
  by_cases e : f=j
  · subst j
    exact fun _ h _ => by rwa [Set.inter_self]
  exact (g.split f j e).piece (Set.Subset.refl _) (Set.Subset.refl _)

end Cluster
end VertexDecision.Cap.Pins
