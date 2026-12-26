import VertexDecision.TreeSpace

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Tilt Relation
open scoped Classical

variable {U K R : Type} (A : Pins U K R) (b : U → Bool)

theorem prev_stays (x : R) : A.owner (A.along.symm x) = A.owner x := by
  simpa using (A.stays (A.along.symm x)).symm

def directed : R ≃ R where
  toFun x := if b (A.owner x) then A.along.symm x else A.along x
  invFun x := if b (A.owner x) then A.along x else A.along.symm x
  left_inv x := by cases e : b (A.owner x) <;> simp [e,A.stays,A.prev_stays]
  right_inv x := by cases e : b (A.owner x) <;> simp [e,A.stays,A.prev_stays]

theorem directed_apply (x : R) : A.directed b x =
    if b (A.owner x) then A.along.symm x else A.along x := rfl

theorem directed_long (x : R) : A.directed b (A.directed b x) ≠ x := by
  cases e : b (A.owner x)
  · simpa [directed_apply,e,A.stays] using A.long x
  simp only [directed_apply,e,ite_true,prev_stays]
  intro h
  have q := congrArg (fun y => A.along (A.along y)) h
  exact A.long x (by simpa using q.symm)

theorem traced {x y : R} (h : Cyclic A.along x y) :
    A.owner y = A.owner x ∧
    (b (A.owner x) = false → Cyclic (A.directed b) x y) ∧
    (b (A.owner x) = true → Cyclic (A.directed b) y x) := by
  induction h with
  | refl => exact ⟨rfl,fun _ => .refl,fun _ => .refl⟩
  | @tail p q _ r ih =>
    change A.along p = q at r
    subst q
    refine ⟨(A.stays p).trans ih.1,fun e => (ih.2.1 e).tail ?_,
      fun e => ReflTransGen.head ?_ (ih.2.2 e)⟩
    · simp [directed_apply,ih.1,e]
    simp [directed_apply,A.stays,ih.1,e]

def reorient : Pins U K R where
  graph := A.graph
  tree := A.tree
  owner := A.owner
  along := A.directed b
  stays x := by rw [directed_apply]; split; exact A.prev_stays _; exact A.stays _
  long := A.directed_long b
  cycle x y e := by
    cases g : b (A.owner x)
    · exact (A.traced b (A.cycle x y e)).2.1 g
    exact (A.traced b (A.cycle y x e.symm)).2.2 (e ▸ g)
  pin := A.pin
  first := A.first
  second := A.second
  root := A.root
  free := A.free

theorem next_corner (x : R) : (A.reorient b).along x =
    if b (A.owner x) then A.along.symm x else A.along x := rfl

def rerooted (P : A.Ancestry) : (A.reorient b).Ancestry :=
  ⟨P.root,P.depth,P.prev,P.entry,P.port,P.host,P.source,P.joint,P.before⟩

end VertexDecision.Cap.Pins
