import VertexDecision.DiskShort

namespace VertexDecision.DiskSection.ShortBand

def orig (g : Fin 3) (i : Index) := (node g i).origin

def capacity (g k : Fin 3) : ℕ :=
  (if k = 1 then 5 else 6) + (if g = k then 2 else 0)

def offset (g k : Fin 3) : ℕ :=
  if k = 0 then 0 else if k = 2 then capacity g 0 + 1
  else capacity g 0 + capacity g 2 + 2

theorem slots : ∀ g k, offset g k + capacity g k ≤ 22 := by decide

def reserve (g k : Fin 3) (m : Fin (capacity g k)) : Index :=
  ⟨offset g k + m.val, (Nat.add_lt_add_left m.isLt _).trans_le (slots g k)⟩

set_option maxRecDepth 5000 in
theorem triangular : ∀ g i k, orig g i = k ∧ orig g (next i) = k ↔
    offset g k ≤ i.val ∧ i.val < offset g k + capacity g k := by decide

theorem reservation (g k : Fin 3) (n : Fin (capacity g k)) :
    orig g (reserve g k n) = k ∧ orig g (next (reserve g k n)) = k :=
  (triangular g _ k).mpr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left n.isLt _⟩

theorem reserves_inj {g k l : Fin 3} {n : Fin (capacity g k)} {m : Fin (capacity g l)}
    (e : reserve g k n = reserve g l m) : k = l ∧ n.val = m.val := by
  have eq := (reservation g k n).1.symm.trans
    ((congrArg (orig g) e).trans (reservation g l m).1)
  subst l
  exact ⟨rfl,Nat.add_left_cancel (congrArg Fin.val e)⟩

theorem trapezoids : ∀ g i, orig g i ≠ orig g (next i) ↔
    keep g i = 8 ∨ keep g i = 17 ∨ keep g i = 27 := by decide

theorem total : ∀ g, capacity g 0 + capacity g 1 + capacity g 2 = 19 := by decide

theorem assign {E : Type} (g : Fin 3) (sort : Equiv.Perm (Fin 3)) (rim : E → Fin 3)
    (num : E → ℕ) (lt : ∀ e, num e < capacity g (sort.symm (rim e)))
    (unique : Function.Injective (fun e => (rim e,num e))) :
    ∃ seat : E → Index, Function.Injective seat ∧
      ∀ e, sort (orig g (seat e)) = rim e ∧ sort (orig g (next (seat e))) = rim e := by
  let k (e : E) := sort.symm (rim e)
  let id (e : E) : Fin (capacity g (k e)) := ⟨num e,lt e⟩
  refine ⟨fun e => reserve g (k e) (id e),?_,?_⟩
  · intro e f h
    have r := reserves_inj h
    exact unique (Prod.ext (sort.symm.injective r.1) r.2)
  intro e
  obtain ⟨h,l⟩ := reservation g (k e) (id e)
  change sort (orig g (reserve g (k e) (id e))) = rim e ∧
    sort (orig g (next (reserve g (k e) (id e)))) = rim e
  rw [h,l]
  exact ⟨sort.apply_symm_apply _,sort.apply_symm_apply _⟩

end VertexDecision.DiskSection.ShortBand
