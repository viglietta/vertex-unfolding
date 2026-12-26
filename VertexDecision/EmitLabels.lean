import VertexDecision.EmitIndexed
import Mathlib.Logic.Equiv.Fin.Basic

namespace VertexDecision.ETR

variable {A B : Type} (e : A ≃ B)

def Term.rename : Term A → Term B
  | .var x => .var (e x)
  | .int i => .int i
  | .add x y => .add (rename x) (rename y)
  | .sub x y => .sub (rename x) (rename y)
  | .mul x y => .mul (rename x) (rename y)

def Formula.rename : Formula A → Formula B
  | .const b => .const b
  | .eq x y => .eq (x.rename e) (y.rename e)
  | .le x y => .le (x.rename e) (y.rename e)
  | .lt x y => .lt (x.rename e) (y.rename e)
  | .and p q => .and (rename p) (rename q)
  | .or p q => .or (rename p) (rename q)

theorem Term.on_names (t : Term A) (w : B → ℝ) :
    (t.rename e).eval w = t.eval (w ∘ e) := by
  induction t <;> simp_all [rename,eval]

theorem Term.preserve (t : Term A) (n : ℕ) :
    (t.rename e).degree = t.degree ∧ (t.rename e).size = t.size ∧
      ((t.rename e).bounded n ↔ t.bounded n) := by
  induction t <;> simp_all [rename,degree,size,bounded]

theorem Formula.on_names (t : Formula A) (w : B → ℝ) :
    (t.rename e).eval w ↔ t.eval (w ∘ e) := by
  induction t <;> simp_all [rename,eval,Term.on_names]

theorem Formula.preserve (t : Formula A) (n : ℕ) :
    (t.rename e).size = t.size ∧ ((t.rename e).quadratic n ↔ t.quadratic n) := by
  induction t with
  | eq x y | le x y | lt x y =>
    simp [rename,size,quadratic,(x.preserve e n).1,(x.preserve e n).2.1,
      (x.preserve e n).2.2,(y.preserve e n).1,(y.preserve e n).2.1,(y.preserve e n).2.2]
  | _ => simp_all [rename,size,quadratic]

theorem Formula.rename_iff (t : Formula A) :
    (∃ w, (t.rename e).eval w) ↔ ∃ w, t.eval w := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨_,(t.on_names e w).mp h⟩
  · rintro ⟨w,h⟩
    exact ⟨w ∘ e.symm,(t.on_names e _).mpr (by simpa [Function.comp_def] using h)⟩

end VertexDecision.ETR

namespace VertexDecision
open ETR

def labels (f v : ℕ) := f*(v*2)+(f+f*(f*3))

theorem label_count (f v : ℕ) : labels f v = Instance.variableCount f v := by
  unfold labels Instance.variableCount
  ring

def number (f v : ℕ) : Names (Fin f) (Fin v) ≃ Fin (labels f v) :=
  (Equiv.sumCongr
    ((Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans
      finProdFinEquiv)).trans finProdFinEquiv)
    ((Equiv.sumCongr (Equiv.refl _)
      ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans
        finSumFinEquiv)).trans finSumFinEquiv

variable {f v l : ℕ}

def Indexed.formula (u : Indexed f v) : Formula (Fin (labels f v)) :=
  u.output.1.rename (number f v)

theorem Instance.Presents.encoded {P : Instance} {u : Indexed f v}
    (e : P.Presents u) (h : P.restricted) (c : CoordBound P.coord l) :
    u.formula.quadratic (l+1) ∧ u.formula.size ≤ 14190*f^2+46135*f+3 ∧
      ((∃ w, u.formula.eval w) ↔ P.unfolds) := by
  obtain ⟨good,size,cost,ok⟩ := e.upper h c
  obtain ⟨a,b⟩ := u.output.1.preserve (number f v) (l+1)
  exact ⟨b.mpr good,a.trans_le (size.trans cost),(u.output.1.rename_iff _).trans ok⟩

end VertexDecision
