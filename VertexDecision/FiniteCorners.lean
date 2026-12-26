import VertexDecision.FixedAtlas

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Cap Tilt Lock Lock.Plate VertexDecision.Array
open scoped Classical

variable {m n : ℕ} (Q : Fin m → Equation (Fin n)) (x y : (printKit Q).Flag)

theorem sameFlag : x = y ↔ x.1 = y.1 ∧ token Q x = token Q y := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  obtain ⟨u,i⟩ := x
  obtain ⟨v,j⟩ := y
  rintro ⟨e,t⟩
  change u = v at e
  subst v
  have k : i = j := Subtype.ext (congrArg (fun u : Library.Token => u.val) t)
  rw [k]

theorem after_eq : (printKit Q).turn x = y ↔
    x.1 = y.1 ∧ Library.after (model Q x.1) (token Q x) (token Q y) := by
  have a : Perimeter ((printKit Q).list x.1) ∧ x.2.val ∈ Lock.Plate.corners ((printKit Q).list x.1) :=
    ⟨(printKit Q).ring _,x.2.property⟩
  rw [sameFlag,Library.after,decide_eq_true_eq,model_ok]
  unfold Library.nextPoint
  rw [show (token Q x).val = x.2.val from rfl,dite_eq_left a,Subtype.ext_iff]
  rfl

theorem before_eq : (printKit Q).turn.symm x = y ↔
    x.1 = y.1 ∧ Library.before (model Q x.1) (token Q x) (token Q y) := by
  have a : Perimeter ((printKit Q).list x.1) ∧ x.2.val ∈ Lock.Plate.corners ((printKit Q).list x.1) :=
    ⟨(printKit Q).ring _,x.2.property⟩
  rw [sameFlag,Library.before,decide_eq_true_eq,model_ok]
  unfold Library.prevPoint
  rw [show (token Q x).val = x.2.val from rfl,dite_eq_left a,Subtype.ext_iff]
  rfl

end VertexDecision.Trace.Build
