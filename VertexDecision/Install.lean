import VertexDecision.MobileShield

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Near)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot} {i j : ℕ}
    {a : Fin 8} {t : Test} {b : Bool}


variable {u v p q : Main Q} {w r f g : Pole} {c d : Bool}

namespace Design
variable (D : Design Q s)

def assembly : Main Q ⊕ Tags (describe Q (s^4)) → V2 → V2
  | .inl u => D.draw u
  | .inr t => D.tagPose t.val.1 t.val.2.1 t.val.2.2

theorem face_eq (t : Tags (describe Q (s^4))) :
    D.assembly (.inr t) '' Lock.Plate.corners (sheet (describe Q (s^4)) s (.inr t)) =
      D.screen t.val.1 t.val.2.1 t.val.2.2 := by
  change _ '' Lock.Plate.corners (tagList s) = _
  rw [tag_set]
  rfl

theorem installed : Installed (describe Q (s^4)) s (graph Q) (socket Q) D.assembly := by
  refine ⟨?_,?_,D.pin,?_⟩
  · rintro (p|t)
    · exact D.scaled p
    · change ∀ x ∈ Lock.Plate.corners (tagList s), ∀ y ∈ Lock.Plate.corners (tagList s),
        sq2 (D.tagPose t.val.1 t.val.2.1 t.val.2.2 x-D.tagPose t.val.1 t.val.2.1 t.val.2.2 y) = tagFactor s*sq2 (x-y)
      rw [tag_set]
      intro x hx y hy
      have e := (D.tag_pin t.val.1 t.val.2.1 t.val.2.2).2 x hx y hy
      have a : 0 < 1+s^2 := by positivity
      rw [tagFactor]
      field_simp
      linarith
  · rintro (p|t) (q|v) ne
    · exact D.main_clear (fun h => ne (congrArg Sum.inl h))
    · rw [D.face_eq]
      exact backward (D.core_clear v.property p)
    · rw [D.face_eq]
      exact D.core_clear t.property q
    · rw [D.face_eq,D.face_eq]
      exact D.screens_clear t.property v.property (fun h => ne (congrArg Sum.inr (Subtype.ext h)))
  · rintro ⟨⟨u,w,c⟩,h⟩
    have x : Usable Q s u w c := h
    obtain ⟨v,r,k⟩ := next_to x.active
    have e := (D.bonded_map k.standing w (tagPoint s c)).trans (D.tag_pin u w c).1.symm
    cases c <;> exact e

end Design

theorem design (tiny : Tiny s) (sat : Satisfiable Q) : Nonempty (Design Q s) := by
  have h := Scale.fourth tiny.1 tiny.sm
  obtain ⟨p,l,r,_⟩ := VertexDecision.Array.realize h.positive h.tiny sat
  exact ⟨tiny,p,l,r⟩

theorem construct (tiny : Tiny s) (sat : Satisfiable Q) : installable Q s := by
  obtain ⟨D⟩ := design tiny sat
  exact ⟨D.assembly,D.installed⟩

theorem installable_iff (Q : Fin m → Equation (Fin n)) (tiny : Tiny s) :
    installable Q s ↔ Satisfiable Q := ⟨extract tiny,construct tiny⟩

theorem installed_real_iff {V : Type} [Fintype V] [RealSystem.Enumeration V] (t : ETR.Formula V)
    (tiny : Tiny s) : installable (Reduction.generate t).equations s ↔ ∃ x, t.eval x :=
  (installable_iff _ tiny).trans (Reduction.equations_iff t).symm

end VertexDecision.Trace.Build
