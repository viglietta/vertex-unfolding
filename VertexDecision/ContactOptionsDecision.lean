import VertexDecision.ContactOptionsSphere

noncomputable section
namespace VertexDecision.ContactOptions
open Flare StrictTree

variable {F V : Type} {u : F → V → Prop} {p : V → V3}
    {face : F → V3 → Prop} {adj : V → V → Prop}

def Contacts (points tree : Bool) (D : Development face) : Prop :=
  let A := fun i => polygon (face i) (D.place i)
  (points = true → ∀ i j, i ≠ j → Disjoint (A i) (A j) ∨
    ∃ x, face i x ∧ face j x ∧ D.place i x = D.place j x ∧ A i ∩ A j = {D.place i x}) ∧
  (tree = true → ∃ T : StrictTree.Tree F,
    ∀ i j, i ≠ j → (T.adj i j ↔ ¬Disjoint (A i) (A j)))

theorem contacts_iff (inj : Function.Injective p) (D : Development (FaceOn p u))
    (points tree : Bool) : Contacts points tree D ↔ Rules points tree u (placed p u D) := by
  have e (i : F) : polygon (FaceOn p u i) (D.place i) = shape u (placed p u D) i := by
    unfold polygon shape
    congr 1
    ext q
    constructor
    · rintro ⟨_,⟨v,a,rfl⟩,rfl⟩
      exact ⟨v,a,rfl⟩
    rintro ⟨v,a,rfl⟩
    exact ⟨p v,⟨v,a,rfl⟩,rfl⟩
  simp only [Contacts,Rules,Full,MatchingPoints,e]
  refine and_congr_left' (forall_congr' fun _ => forall_congr' fun i =>
    forall_congr' fun j => forall_congr' fun _ => or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨_,⟨v,a,rfl⟩,⟨w,b,h⟩,l,g⟩
    obtain rfl := inj h
    exact ⟨_,⟨a,b,l⟩,g⟩
  rintro ⟨v,⟨a,b,l⟩,g⟩
  exact ⟨p v,⟨v,a,rfl⟩,⟨v,b,rfl⟩,l,g⟩

namespace Printer
open ETR

variable [Fintype F] [Fintype V]

theorem count_vars :
    Fintype.card (Vars F V) =
      5 * Fintype.card F * Fintype.card V + 2 * Fintype.card F +
      7 * Fintype.card F ^ 2 + 3 * Fintype.card F ^ 2 * Fintype.card V := by
  simp only [Vars,Slot,Names,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  ring

variable [DecidableEq F] [DecidableEq V]
  (fs : List F) (vs : F → List V) (pos : V → Point) (root : F)
  (full : ∀ i, i ∈ fs) (P : PolyhedralSphere face (spatial ∘ pos) (uses vs) adj)

include full P

theorem sphere_correct (points tree : Bool) (more : (F → V → V2) → Prop) :
    (∃ w, (build fs vs pos root points tree).eval w ∧ more (coords w)) ↔
    ∃ D : Development face, D.connected ∧
      more (fun i v => D.place i (spatial (pos v))) ∧ Contacts points tree D := by
  rw [correct fs vs full pos root P.distinct,without_extreme P]
  have eq := P.corners
  subst face
  exact exists_congr fun D => and_congr_right' (and_congr_right'
    (contacts_iff P.distinct D points tree).symm)

theorem sphere_upper (points tree : Bool) {m l : ℕ} (arity : ∀ i, (vs i).length ≤ m)
    (bound : CoordBound pos l) :
    (build fs vs pos root points tree).size ≤ totalCost fs.length m ∧
    (build fs vs pos root points tree).quadratic (2*l+4) ∧
    ((∃ w, (build fs vs pos root points tree).eval w) ↔
      ∃ D : Development face, D.connected ∧ Contacts points tree D) := by
  have h := cap_build fs vs arity pos root points tree bound
  refine ⟨h.2,h.1,?_⟩
  simpa only [and_true,true_and] using sphere_correct fs vs pos root full P points tree (fun _ => True)

end Printer
end VertexDecision.ContactOptions
