import VertexDecision.TableSize

namespace VertexDecision.Table
open RealSystem.Circuit ETR Flare

theorem sumCost {X : Type} (l : List X) (f : X → ℕ) (m : ℕ) (k : ∀ x ∈ l, f x ≤ m) :
    (l.map f).sum ≤ l.length*m := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih fun i h => k i (List.mem_cons_of_mem _ h)) (k x List.mem_cons_self)

theorem pointCost_le {x : Point} {l : ℕ}
    (h : |x.1| ≤ 2^l ∧ |x.2.1| ≤ 2^l ∧ |x.2.2| ≤ 2^l) :
    pointCost x ≤ 3*(l+3) := by
  have e : (2:ℤ)^l < 2^(l+1) := pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self l)
  have a := digits_lt (h.1.trans_lt e)
  have b := digits_lt (h.2.1.trans_lt e)
  have c := digits_lt (h.2.2.trans_lt e)
  unfold pointCost
  omega

theorem rowCost_le {v : ℕ} (r : List (Fin v)) (h : r.length ≤ 18) :
    rowCost (r.map Fin.val) ≤ 18*(v+1)+1 := by
  unfold rowCost
  rw [List.map_map]
  apply Nat.add_le_add_right
  refine (sumCost r _ (v+1) ?_).trans (Nat.mul_le_mul_right _ h)
  intro i _
  exact Nat.add_le_add_right ((Nat.log2_le_self _).trans i.isLt.le) _

def costBound (n l : ℕ) := n + n*(3*(l+3)) + n*(18*(n+1)+1) + 1

variable {a : Table} {task : Prop} {l n : ℕ}

theorem Describes.budget (h : a.Describes task l)
    (g : a.rows.length + a.coordinates.length ≤ n) :
    a.restricted ∧ a.size ≤ costBound n l := by
  obtain ⟨P,p,c,_,u,eq,⟨e⟩⟩ := h
  refine ⟨⟨P,⟨u,eq,⟨e⟩⟩,p⟩,?_⟩
  have x : a.coordinates.length ≤ n := by omega
  have f : a.rows.length ≤ n := by omega
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add g ?_) ?_) _
  · refine (sumCost _ _ (3*(l+3)) ?_).trans (Nat.mul_le_mul_right _ x)
    intro y hy
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
    rw [atVertex u eq,e.coord]
    exact pointCost_le (c _)
  · refine (sumCost _ _ (18*(a.coordinates.length+1)+1) ?_).trans
      (Nat.mul_le_mul f (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right x _)) _))
    intro y hy
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
    rw [atFace u eq]
    exact rowCost_le _ ((e.length j).trans_le (p.2.1 _))

end VertexDecision.Table
