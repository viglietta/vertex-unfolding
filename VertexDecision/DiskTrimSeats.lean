import VertexDecision.DiskTrim

namespace VertexDecision.DiskSection.Trim

def orig (g : Fin 3) (i : Index) := (node g i).origin

def capacity (g k : Fin 3) : ℕ := (if k = 1 then 9 else 8) - (if g = k then 2 else 0)

def offset (g k : Fin 3) : ℕ :=
  if k = 0 then 0 else if k = 2 then 9 - (if g = 0 then 2 else 0)
  else 18 - (if g = 1 then 0 else 2)

theorem slots : ∀ g k, offset g k + capacity g k ≤ 26 := by decide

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

theorem total : ∀ g, capacity g 0 + capacity g 1 + capacity g 2 = 23 := by decide

theorem select (n : Fin 3 → ℕ) (bound : ∀ k, n k ≤ 8) (sum : n 0 + n 1 + n 2 ≤ 21) :
    ∃ g, (n 1 ≤ 7 → g = 1) ∧ ∀ k, n k ≤ capacity g k := by
  have casesK : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have z := bound 0
  have o := bound 1
  have t := bound 2
  by_cases a : n 1 ≤ 7
  · refine ⟨1,fun _ => rfl,fun k => ?_⟩
    rcases casesK k with rfl|rfl|rfl
    · exact z
    · exact a
    exact t
  have small : n 0 ≤ 6 ∨ n 2 ≤ 6 := by omega
  rcases small with j|j
  · refine ⟨0,fun h => (a h).elim,fun k => ?_⟩
    rcases casesK k with rfl|rfl|rfl
    · exact j
    · exact o.trans (by decide)
    exact t
  refine ⟨2,fun h => (a h).elim,fun k => ?_⟩
  rcases casesK k with rfl|rfl|rfl
  · exact z
  · exact o.trans (by decide)
  exact j

theorem assign {E : Type} (n : Fin 3 → ℕ) (bound : ∀ k, n k ≤ 8)
    (sum : n 0 + n 1 + n 2 ≤ 21) (sort : Equiv.Perm (Fin 3)) (rim : E → Fin 3)
    (num : E → ℕ) (lt : ∀ e, num e < n (rim e))
    (unique : Function.Injective (fun e => (rim e,num e))) :
    ∃ (g : Fin 3) (seat : E → Index), (n (sort 1) ≤ 7 → g = 1) ∧
      Function.Injective seat ∧ ∀ e, sort (orig g (seat e)) = rim e ∧
        sort (orig g (next (seat e))) = rim e := by
  have perm := Equiv.sum_comp sort n
  have tri (f : Fin 3 → ℕ) : ∑ i, f i = f 0 + f 1 + f 2 := by
    rw [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide,
      Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton,add_assoc]
  rw [tri,tri] at perm
  obtain ⟨g,priority,cap⟩ := select (fun i => n (sort i)) (fun _ => bound _)
    (perm.trans_le sum)
  let k (e : E) := sort.symm (rim e)
  have lim (e : E) : n (rim e) ≤ capacity g (k e) := by
    simpa only [k,Equiv.apply_symm_apply] using cap (k e)
  let id (e : E) : Fin (capacity g (k e)) := ⟨num e,(lt e).trans_le (lim e)⟩
  refine ⟨g,fun e => reserve g (k e) (id e),priority,?_,?_⟩
  · intro e f h
    have r := reserves_inj h
    exact unique (Prod.ext (sort.symm.injective r.1) r.2)
  intro e
  obtain ⟨h,l⟩ := reservation g (k e) (id e)
  change sort (orig g (reserve g (k e) (id e))) = rim e ∧
    sort (orig g (next (reserve g (k e) (id e)))) = rim e
  rw [h,l]
  exact ⟨sort.apply_symm_apply _,sort.apply_symm_apply _⟩

end VertexDecision.DiskSection.Trim
