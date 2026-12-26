import VertexDecision.Size
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace VertexDecision.ETR
open Flare
variable {A B F V : Type}

def Term.degree : Term A → ℕ
  | .int _ => 0
  | .var _ => 1
  | .mul a b => a.degree + b.degree
  | .add a b | .sub a b => max a.degree b.degree

def Term.bounded (bits : ℕ) : Term A → Prop
  | .int c => |c| < (2:ℤ)^bits
  | .var _ => True
  | .mul a b | .add a b | .sub a b => a.bounded bits ∧ b.bounded bits

def Formula.quadratic (bits : ℕ) : Formula A → Prop
  | .const _ => True
  | .eq a b | .le a b | .lt a b =>
    a.degree ≤ 2 ∧ b.degree ≤ 2 ∧ a.bounded bits ∧ b.bounded bits
  | .and a b | .or a b => a.quadratic bits ∧ b.quadratic bits

variable {bits : ℕ}

theorem quad_all {xs : List B} {f : B → Formula A}
    (ok : ∀ x, (f x).quadratic bits) : (allOf xs f).quadratic bits := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨ok x,ih⟩

theorem quad_some {xs : List B} {f : B → Formula A}
    (ok : ∀ x, (f x).quadratic bits) : (someOf xs f).quadratic bits := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨ok x,ih⟩

theorem quad_lines (xs ys : List V) (f h : F) : (lines xs ys f h).quadratic bits := by
  refine ⟨?_, quad_all ?_, quad_all ?_, quad_all ?_, quad_all ?_⟩
  all_goals simp [dot,nrm,xy,offset,Formula.quadratic,Term.degree,Term.bounded]


theorem quad_parent (xs : List V) (f h : F) : (parent xs h f).quadratic bits := by
  refine ⟨?_,quad_some ?_⟩ <;> simp [rnk,xy,Formula.quadratic,Term.degree,Term.bounded]

def CoordBound (pos : V → Point) (l : ℕ) :=
  ∀ i, |(pos i).1| ≤ 2^l ∧ |(pos i).2.1| ≤ 2^l ∧ |(pos i).2.2| ≤ 2^l

variable [DecidableEq F] [DecidableEq V] (fs : List F) (vs : F → List V) (pos : V → Point)
    (root : F)

theorem quad_compile {l : ℕ} (bound : CoordBound pos l) :
    (compile fs vs pos root).quadratic (2*l+4) := by
  apply quad_all
  intro f
  refine ⟨quad_all ?_,quad_all ?_,trivial,quad_some (fun _ => quad_parent _ _ _)⟩
  · intro i
    apply quad_all
    intro j
    have d := distance_bits (pos i) (pos j) l (by
      simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      exact ⟨(bound i).1,(bound i).2.1,(bound i).2.2,(bound j).1,(bound j).2⟩)
    simp [rigid,xy,diff,dot,Formula.quadratic,Term.degree,Term.bounded,abs_of_nonneg d.1,d.2]
  · intro h
    split
    · trivial
    · exact quad_lines _ _ _ _

omit [DecidableEq F] [DecidableEq V] in
theorem vars [Fintype F] [Fintype V] :
    Fintype.card (Names F V) =
      2 * Fintype.card F * Fintype.card V + Fintype.card F + 3 * Fintype.card F ^ 2 := by
  simp only [Names,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

theorem upper [Fintype F] [Fintype V] {m l : ℕ} {face : F → V3 → Prop} {adj : V → V → Prop}
    (P : PolyhedralSphere face (spatial ∘ pos) (uses vs) adj)
    (full : ∀ f, f ∈ fs) (arity : ∀ f, (vs f).length ≤ m) (coords : CoordBound pos l) :
    (compile fs vs pos root).size ≤ budget fs.length m ∧
    (compile fs vs pos root).quadratic (2*l+4) ∧
    ((∃ w, (compile fs vs pos root).eval w) ↔ ∃ d : Development face, d.connected) :=
  ⟨size_compile fs vs pos root m arity,quad_compile fs vs pos root coords,
   correct vs fs full pos root P.corners P.distinct⟩

end VertexDecision.ETR
