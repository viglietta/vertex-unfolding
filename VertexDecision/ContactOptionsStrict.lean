import VertexDecision.ContactOptionsDecision

noncomputable section
namespace VertexDecision.ContactOptions
open Flare StrictTree

variable {F V : Type} {u : F → V → Prop} {p : V → V3} {z : F → V → V2}
    {T : StrictTree.Tree F}

theorem full_noCrossing {X : Type} {r : X → ℝ} {G : X → X → Prop}
    (h : Full u z T) (face : X → F) (point : X → V2)
    (inside : ∀ x, point x ∈ shape u z (face x))
    (unique : ∀ x y, point x = point y → face x = face y → x = y)
    (located : ∀ x y, G x y → point x = point y) : PlaneBranches.NoCrossing point r G := by
  intro a b c d ab i j _ ac _
  have eq := located a c ac
  have three := no_three h (inside a) (ab.symm ▸ inside b : point a ∈ shape u z (face b))
    (eq.symm ▸ inside c : point a ∈ shape u z (face c))
  exfalso
  rcases three with e|e|e
  · exact i.ne (congrArg r (unique a b ab e))
  · exact j.ne (congrArg r (unique b c (ab.symm.trans eq) e))
  exact (i.trans j).ne (congrArg r (unique c a eq.symm e).symm)

private theorem point_apart {A B : Set V2} {q : V2} (hit : A ∩ B = {q}) :
    Disjoint (interior A) (interior B) := by
  have sub : interior A ∩ interior B ⊆ {q} := by
    rw [← hit]
    exact Set.inter_subset_inter interior_subset interior_subset
  apply Set.disjoint_left.mpr
  intro x a b
  have e : x = q := sub ⟨a,b⟩
  have same := Set.Subset.antisymm sub (Set.singleton_subset_iff.mpr
    (show q ∈ interior A ∩ interior B from e ▸ (show x ∈ interior A ∩ interior B from ⟨a,b⟩)))
  have op : IsOpen (interior A ∩ interior B) := isOpen_interior.inter isOpen_interior
  rw [same] at op
  exact not_isOpen_singleton _ op

theorem conditions_of_exact (m : StrictTree.Metric p u z) (h : Exact u z T) :
    Conditions p u T.root z T.rank := by
  refine ⟨m,?_,?_⟩
  · intro i j ne
    apply (separation_iff _ _).mp
    rcases ((exact_iff_both T).mp h).1 i j ne with dis|⟨v,_,one⟩
    · exact dis.mono interior_subset interior_subset
    exact point_apart one
  intro i
  by_cases ne : i = T.root
  · exact .inl ne
  have lt := T.down i ne
  have diff : T.parent i ≠ i := fun e => lt.ne (congrArg T.rank e)
  obtain ⟨v,l,_⟩ := (h _ _ diff).1 (.inr ⟨ne,rfl⟩)
  exact .inr ⟨_,lt,v,l⟩

theorem strict_opens_iff [Fintype F] (inj : Function.Injective p) :
    StrictTree.Opens p u ↔ Opens p u true true (fun _ => True) := by
  constructor
  · rintro ⟨z,T,m,v,h⟩
    obtain ⟨D,c,a⟩ := ETR.Hinge.witness inj (conditions_of_exact m h)
    have e : placed p u D = z := funext fun i => funext (a i)
    refine ⟨D,c,?_⟩
    rw [e]
    exact ⟨v,trivial,strict_iff.mpr ⟨T,h⟩⟩
  rintro ⟨D,_,v,_,r⟩
  obtain ⟨T,h⟩ := strict_iff.mp r
  exact ⟨placed p u D,T,fun i a b ha hb => D.rigid _ _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩,v,h⟩

namespace Printer
open ETR

theorem strict_upper [Fintype F] [Finite V] [DecidableEq F] [DecidableEq V]
    (fs : List F) (vs : F → List V) (pos : V → Point) (root : F)
    {m l : ℕ} (arity : ∀ i, (vs i).length ≤ m) (bound : CoordBound pos l)
    (full : ∀ i, i ∈ fs) (inj : Function.Injective (spatial ∘ pos)) :
    (build fs vs pos root true true).size ≤ totalCost fs.length m ∧
    (build fs vs pos root true true).quadratic (2*l+4) ∧
    ((∃ w, (build fs vs pos root true true).eval w) ↔ StrictTree.Opens (spatial ∘ pos) (uses vs)) := by
  rw [strict_opens_iff inj]
  exact upper fs vs arity pos root true true bound full inj

end Printer
end VertexDecision.ContactOptions
