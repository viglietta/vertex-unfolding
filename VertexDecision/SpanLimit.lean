import VertexDecision.Budget

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate
open scoped Classical

variable {U K : Type} {D : U → Descriptor} {s : ℝ}

def sizeAt (D : U → Descriptor) (s : ℝ) : U ⊕ Tags D → ℝ :=
  Sum.elim (fun u => (D u).widthAt s) (fun _ => tagSize s)

def limitAt (D : U → Descriptor) (s : ℝ) : U ⊕ Tags D → V2 → ℝ :=
  Sum.elim (fun u => (D u).budget s) (fun _ _ => tagSize s)

theorem main_tag (t : Tags D) : (D t.val.1).large = true := by
  obtain ⟨⟨u,w,k⟩,g⟩ := t
  cases k
  · exact connected_face (p := w) g
  · exact connected_face (p := w) ((D u).owns_bond w g)

theorem host_bound (h : Tiny s) (t : Tags D) :
    (D t.val.1).budget s ((D t.val.1).atFlag s (markAt t)) ≤ tagSize s := by
  have g : specialAt (D t.val.1) s ((D t.val.1).atFlag s (markAt t)) := by
    apply Or.inl
    have e : peg t.val.2.1 (some t.val.2.2) = markAt t := by
      unfold markAt
      cases t.val.2.2 <;> rfl
    exact ⟨t.val.2.1,t.val.2.2,by rw [e]; exact marking t,by rw [e]⟩
  rw [Descriptor.budget,ite_eq_left (main_tag t),ite_eq_left g]
  exact (size_order h).2.2.2.2.1

theorem tag_bound (h : Tiny s) (t : Tags D) : tagSize s ≤ (D t.val.1).widthAt s := by
  rw [boosted _ _ (main_tag t)]
  exact (size_order h).2.2.2.2.2

namespace Skeleton
variable (G : Skeleton U K) [Fintype U] [Fintype K] [Nonempty U]

def Proper (G : Skeleton U K) :=
  ∀ i, (G.kind (G.graph.left i)).Compatible (G.kind (G.graph.right i))

theorem budgets (h : Tiny s) (p : G.Proper) :
    (G.kit h).Budgets (sizeAt G.kind s) (limitAt G.kind s) := by
  constructor
  · rintro (u|t) x _
    · exact (G.kind u).own_allowance h x
    · exact le_rfl
  · rintro (i|t)
    · exact paired_allowance h (p i) (G.paired i)
    · exact host_bound h t
  · rintro (i|t)
    · exact paired_allowance h (Descriptor.compat_symm (p i)) (G.paired i).reverse
    · exact tag_bound h t

end Skeleton
end VertexDecision.Trace.Build
