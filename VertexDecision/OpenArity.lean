import VertexDecision.EmitLabels
import VertexDecision.TotalCost

namespace VertexDecision
open ETR RealSystem.Circuit Flare

variable {V : Type} {l : ℕ}

theorem digits_lt {z : ℤ} (h : |z| < 2^l) : digits z ≤ l+1 := by
  unfold digits
  by_cases p : z.natAbs = 0
  · simp [p]
  have a : z.natAbs < 2^l := by
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  exact Nat.add_le_add_right ((Nat.log2_lt p).mpr a).le _

theorem weight_size {x : Term V} (h : x.bounded l) : weight x ≤ (l+2)*x.size := by
  induction x with
  | var _ => simp [weight,Term.size]
  | int z => simpa only [weight,Term.size,mul_one] using Nat.add_le_add_right (digits_lt (z:=z) (l:=l) h) 1
  | add a b ia ib | sub a b ia ib | mul a b ia ib =>
    rw [weight,Term.size,mul_add,mul_add,mul_one]
    exact Nat.add_le_add (Nat.add_le_add (ia h.1) (ib h.2)) (by omega)

theorem mass_size {t : Formula V} (h : t.quadratic l) : mass t ≤ (l+2)*t.size := by
  induction t with
  | const _ => simp [mass,Formula.size]
  | eq a b | le a b | lt a b =>
    rw [mass,Formula.size,mul_add,mul_add,mul_one]
    exact Nat.add_le_add (Nat.add_le_add (weight_size h.2.2.1) (weight_size h.2.2.2)) (by omega)
  | and a b ia ib | or a b ia ib =>
    rw [mass,Formula.size,mul_add,mul_add,mul_one]
    exact Nat.add_le_add (Nat.add_le_add (ia h.1) (ib h.2)) (by omega)

variable {P : Instance} {f v m : ℕ} {u : Indexed f v}

def Indexed.steps (w : Indexed f v) := w.output.2 + w.output.1.size

theorem Instance.Presents.general (e : P.Presents u) (h : P.valid)
    (c : CoordBound P.coord l) (sides : ∀ a, Flags.mass (P.uses a) ≤ m) :
    u.formula.quadratic (l+1) ∧
    u.steps ≤ 2*Emitter.operations f m ∧
    RealSystem.Circuit.length u.formula ≤ labels f v + (l+3)*Emitter.operations f m ∧
    ((∃ w, u.formula.eval w) ↔ P.unfolds) := by
  obtain ⟨q,z,d⟩ := e.cost c sides
  obtain ⟨a,b⟩ := u.output.1.preserve (number f v) (l+1)
  have fit : u.formula.quadratic (l+1) := b.mpr q
  refine ⟨fit,by unfold Indexed.steps; omega,?_,(u.output.1.rename_iff _).trans (e.iff h)⟩
  rw [RealSystem.Circuit.length,Fintype.card_fin]
  exact Nat.add_le_add_left ((mass_size fit).trans
    (Nat.mul_le_mul_left _ (a.trans_le (z.trans d)))) _

theorem Instance.Presents.unrestricted (e : P.Presents u) (h : P.valid)
    (c : CoordBound P.coord l) :
    u.formula.quadratic (l+1) ∧
    u.steps ≤ 2*Emitter.operations f v ∧
    RealSystem.Circuit.length u.formula ≤ labels f v + (l+3)*Emitter.operations f v ∧
    ((∃ w, u.formula.eval w) ↔ P.unfolds) := by
  classical
  apply e.general h c
  intro a
  have q : Fintype.card P.N = v := (Fintype.card_congr e.node.symm).trans (Fintype.card_fin _)
  exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq q

end VertexDecision
