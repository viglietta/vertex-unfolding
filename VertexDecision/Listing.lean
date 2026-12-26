import VertexDecision.GridCompute

namespace VertexDecision.Scan

structure Listing (α : Type) where
  data : List α
  all : ∀ a, a ∈ data

namespace Listing
variable {α β : Type} {F : α → Type}

def fin (n : ℕ) : Listing (Fin n) := ⟨List.finRange n,List.mem_finRange⟩
def bool : Listing Bool := ⟨[false,true],by intro a; cases a <;> simp⟩

def prod (l : Listing α) (r : Listing β) : Listing (α × β) :=
  ⟨l.data.flatMap fun a => r.data.map fun b => (a,b),fun x =>
    List.mem_flatMap.mpr ⟨x.1,l.all _,List.mem_map.mpr ⟨x.2,r.all _,rfl⟩⟩⟩

def sum (l : Listing α) (r : Listing β) : Listing (α ⊕ β) :=
  ⟨l.data.map Sum.inl ++ r.data.map Sum.inr,by
    rintro (a|b)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,l.all a,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,r.all b,rfl⟩)⟩

def sigma (l : Listing α) (r : ∀ i, Listing (F i)) : Listing (Σ i, F i) :=
  ⟨l.data.flatMap fun i => (r i).data.map (Sigma.mk i),fun x =>
    List.mem_flatMap.mpr ⟨x.1,l.all _,List.mem_map.mpr ⟨x.2,(r x.1).all _,rfl⟩⟩⟩

def filter (l : Listing α) (P : α → Prop) [DecidablePred P] : Listing {x // P x} :=
  ⟨l.data.filterMap fun x => if h : P x then some ⟨x,h⟩ else none,by
    rintro ⟨x,h⟩
    exact List.mem_filterMap.mpr ⟨x,l.all _,by rw [dite_eq_left h]⟩⟩

theorem sigma_bound (l : Listing α) (r : ∀ i, Listing (F i)) {b : ℕ}
    (h : ∀ i, (r i).data.length ≤ b) :
    (l.sigma r).data.length ≤ l.data.length*b := by
  unfold sigma
  dsimp only
  induction l.data with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul,Nat.add_comm (t.length*b)]
    exact Nat.add_le_add (h a) ih

variable [Fintype α] [DecidableEq α] (l : Listing α)

def unique := l.data.dedup

theorem length : l.unique.length = Fintype.card α := by
  have e : l.unique.toFinset = Finset.univ := Finset.eq_univ_of_forall fun a =>
    List.mem_toFinset.mpr (List.mem_dedup.mpr (l.all a))
  exact (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm.trans
    ((congrArg Finset.card e).trans Finset.card_univ)

def names : α ≃ Fin (Fintype.card α) where
  toFun a := ⟨l.unique.idxOf a,by rw [← l.length]; exact List.idxOf_lt_length_of_mem (List.mem_dedup.mpr (l.all a))⟩
  invFun i := l.unique.get (Fin.cast l.length.symm i)
  left_inv a := by
    exact List.idxOf_get (l := l.unique) (a := a) (List.idxOf_lt_length_of_mem (List.mem_dedup.mpr (l.all a)))
  right_inv i := by
    apply Fin.ext
    exact List.Nodup.idxOf_getElem (List.nodup_dedup l.data) (i := i.val) (by rw [show l.data.dedup.length = _ from l.length]; exact i.isLt)

end Listing
end VertexDecision.Scan
