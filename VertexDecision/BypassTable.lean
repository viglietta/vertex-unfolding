import VertexDecision.LinkSearch

namespace VertexDecision.ETR.Hinge
open Flare Rim Relation
variable {F V : Type} [DecidableEq F] [DecidableEq V]
  (fs : List F) (vs : F → List V) (nodes : List V)

def adjacent (x y : V) : Bool :=
  decide (x ≠ y) && fs.any (fun f => fs.any fun g => decide (f ≠ g) &&
    (vs f).contains x && (vs f).contains y && (vs g).contains x && (vs g).contains y)

def spoke (i : V) (f : F) (z : V) : Bool :=
  (vs f).contains i && adjacent fs vs i z && (vs f).contains z

def arc (i : V) : F ⊕ V → F ⊕ V → Bool
  | .inl f,.inr z | .inr z,.inl f => spoke fs vs i f z
  | _,_ => false

def crossingTest : Table F V := fun i f g a b =>
  let l := fs.map Sum.inl ++ nodes.map Sum.inr
  Search.test l (fun x y => arc fs vs i x y &&
    decide (x ≠ .inl a ∧ x ≠ .inl b ∧ y ≠ .inl a ∧ y ≠ .inl b)) (.inl f) (.inl g)

variable {adj : V → V → Prop}
  (full : ∀ f, f ∈ fs) (cover : ∀ i, i ∈ nodes)
  (edges : ∀ x y, adj x y ↔ x ≠ y ∧ ∃ f g, f ≠ g ∧
    uses vs f x ∧ uses vs f y ∧ uses vs g x ∧ uses vs g y)

include full edges
theorem adjacent_iff (x y : V) : adjacent fs vs x y ↔ adj x y := by
  simp only [adjacent,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,full,
    true_and,List.contains_iff_mem,edges,uses,and_assoc]

theorem arc_iff (i : V) (x y : F ⊕ V) :
    arc fs vs i x y ↔ linkEdges (uses vs) adj i x y := by
  cases x <;> cases y <;>
    simp [arc,spoke,linkEdges,adjacent_iff fs vs full edges,uses,and_assoc]

include cover
theorem crossing_ok : Faithful (uses vs) adj (crossingTest fs vs nodes) := by
  intro i f g a b _ _ _ _ _ _ _ _
  have all : ∀ x : F ⊕ V, x ∈ fs.map Sum.inl ++ nodes.map Sum.inr := by
    rintro (j|j)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨j,full j,rfl⟩)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨j,cover j,rfl⟩)
  dsimp only [crossingTest,Bypass]
  rw [Search.test_iff all]
  simp only [Bool.and_eq_true,decide_eq_true_eq,arc_iff fs vs full edges]
  rfl

theorem from_data [Fintype F] (pos : V → Point) (root : F)
    (inj : Function.Injective (spatial ∘ pos)) :
    (∃ w, (build fs vs pos root (crossingTest fs vs nodes)).eval w) ↔
      Opens (spatial ∘ pos) (uses vs) adj :=
  correct fs vs pos root full (crossing_ok fs vs nodes full cover edges) inj

end VertexDecision.ETR.Hinge
