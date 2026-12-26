import SingleCut.Forest
import SingleCut.Mass

namespace SingleCut.Extras

variable {V : Type} {C : V → V → Prop} {L R x y z : V}
variable {items lights : List V} {w : V → Nat} {q U : Nat} {owns : V → Prop}

theorem divisible (scale : ∀ i ∈ items, q ∣ w i) : q ∣ mass items w owns := by
  classical
  unfold mass
  induction items with
  | nil => exact Nat.dvd_zero _
  | cons a tail ih =>
    simp only [List.map_cons, List.sum_cons]
    apply Nat.dvd_add
    · split
      · exact scale a (by simp)
      · exact Nat.dvd_zero _
    · exact ih (fun i h => scale i (List.mem_cons_of_mem _ h))

theorem unitBound (unit : ∀ i ∈ lights, w i = 1) : mass lights w owns ≤ lights.length := by
  classical
  unfold mass
  induction lights with
  | nil => exact Nat.le_refl _
  | cons a tail ih =>
    specialize ih (fun i h => unit i (List.mem_cons_of_mem _ h))
    have ha := unit a (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, ha]
    split <;> omega

theorem rightAtCap (scale : ∀ i ∈ items, q ∣ w i) (unit : ∀ i ∈ lights, w i = 1)
    (small : lights.length < q) (cap : mass items w owns + mass lights w owns = q * U)
    (mem : y ∈ lights) : ¬ owns y := by
  have total : q ∣ mass items w owns + mass lights w owns := cap ▸ Nat.dvd_mul_right q U
  have div : q ∣ mass lights w owns := (Nat.dvd_add_right (divisible scale)).mp total
  have h0 := Nat.eq_zero_of_dvd_of_lt div (Nat.lt_of_le_of_lt (unitBound unit) small)
  intro left
  have gain := mass.gain (P := fun _ => False) (w := w) (fun _ h => h.elim) mem
    (fun h => h) left
  rw [unit y mem, h0] at gain
  omega

theorem rightPartner (notLeft : ¬ Reach C y L) (root : Reach C y L ∨ Reach C y R)
    (diff : y ≠ R) (nbr : ∀ a, C y a → a = L ∨ a = x ∨ a = z) :
    ¬ (Reach C x L ∧ Reach C z L) := by
  rintro ⟨xl, zl⟩
  cases root.resolve_left notLeft with
  | refl => exact diff rfl
  | step e _ =>
    apply notLeft
    apply Reach.step e
    rcases nbr _ e with h | h | h
    · rw [h]
      exact .refl _
    · rw [h]
      exact xl
    · rw [h]
      exact zl

theorem pairExcluded (scale : ∀ i ∈ items, q ∣ w i) (unit : ∀ i ∈ lights, w i = 1)
    (small : lights.length < q)
    (cap : mass items w (fun i => Reach C i L) + mass lights w (fun i => Reach C i L) = q * U)
    (mem : y ∈ lights) (root : Reach C y L ∨ Reach C y R)
    (diff : y ≠ R) (nbr : ∀ a, C y a → a = L ∨ a = x ∨ a = z) :
    ¬ (Reach C x L ∧ Reach C z L) :=
  rightPartner (rightAtCap (owns := fun i => Reach C i L) scale unit small cap mem) root diff nbr

end SingleCut.Extras

namespace SingleCut.Forest

variable {V E : Type}

def cutAdj (u v : E → V) (internal cut : E → Prop) (a b : V) : Prop :=
  ∃ e, internal e ∧ cut e ∧ ((u e = a ∧ v e = b) ∨ (u e = b ∧ v e = a))

variable {u v : E → V} {internal old new : E → Prop}

theorem cutAdj_symm {a b : V} (h : cutAdj u v internal old a b) :
    cutAdj u v internal old b a := by
  obtain ⟨e, i, m, h⟩ := h
  exact ⟨e, i, m, h.symm⟩

theorem loss_of_mask {e : E} (survive : ∀ i, old i → i ≠ e → new i) :
    AtMostOneLoss (cutAdj u v internal old) (cutAdj u v internal new) := by
  intro a b c d ab noAB cd noCD
  obtain ⟨i, ii, oi, hi⟩ := ab
  obtain ⟨j, ij, oj, hj⟩ := cd
  have ie : i = e := Classical.byContradiction fun h => noAB ⟨i, ii, survive i oi h, hi⟩
  have je : j = e := Classical.byContradiction fun h => noCD ⟨j, ij, survive j oj h, hj⟩
  rw [ie] at hi
  rw [je] at hj
  rcases hi with ⟨ua, vb⟩ | ⟨ub, va⟩ <;>
    rcases hj with ⟨uc, vd⟩ | ⟨ud, vc⟩
  · exact .inl ⟨ua.symm.trans uc, vb.symm.trans vd⟩
  · exact .inr ⟨ua.symm.trans ud, vb.symm.trans vc⟩
  · exact .inr ⟨va.symm.trans vd, ub.symm.trans uc⟩
  · exact .inl ⟨va.symm.trans vc, ub.symm.trans ud⟩

end SingleCut.Forest
