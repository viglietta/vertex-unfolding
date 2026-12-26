import VertexDecision.DiskShortAdj
import VertexDecision.SurfaceCycles

namespace VertexDecision.DiskSection.ShortBand
open Flare

variable (d : Fin 3)

theorem irreflexive (x : Pt) : ¬edge d x x := by
  have no (x : Pt) (a : Arc d x x) : False := by
    cases x with
    | inl k => cases a; contradiction
    | inr i =>
      cases i with
      | none => cases a
      | some j =>
        have h : ∀ u v, Arc d u v → u = band j → v = band j → False := by
          intro u v h
          cases h <;> simp [base,band,tip]
          rintro rfl
          exact next_ne _
        exact h _ _ a rfl rfl
  exact fun e => e.elim (no x) (no x)

theorem reverseEdge (x y : Pt) : edge d x y → edge d y x := Or.symm

private theorem base_band {i : Index} {k : Fin 3} (e : edge d (base k) (band i)) :
    k = orig d i := by
  rcases e with h|h
  · have u : ∀ x y, Arc d x y → x = base k → y = band i → k = orig d i := by
      intro x y h
      cases h <;> simp [base,band,tip]
      grind
    exact u _ _ h rfl rfl
  · cases h

theorem circuit (f : Panel) : Circuit (has d f) (edge d) := by
  rcases f with ⟨b,i⟩
  have n : band i ≠ band (next i) := by simp [band,(next_ne i).symm]
  cases b
  · by_cases e : orig d i = orig d (next i)
    · refine Circuit.triangle (irreflexive d) (reverseEdge d)
        (a := base (orig d i)) (b := band i) (c := band (next i))
        (by simp [base,band]) (by simp [base,band]) n (.inl (.spoke _)) (.inl (.ledge _))
        (by rw [e]; exact .inr (.spoke _)) ?_
      intro v
      simp [← cycle_has,cycle,seq,e]
    · refine Circuit.quad (irreflexive d) (reverseEdge d)
        (a := base (orig d i)) (b := band i) (c := band (next i)) (d := base (orig d (next i)))
        (by simp [base,band]) (by simp [base,band])
        (.inl (.spoke _)) (.inl (.ledge _)) (.inr (.spoke _)) (.inr (.boundary _ _ e))
        (fun h => e (base_band d h)) (fun h => e (base_band d (reverseEdge d _ _ h)).symm) ?_
      intro v
      simp [← cycle_has,cycle,seq,e]
  · refine Circuit.triangle (irreflexive d) (reverseEdge d)
      (a := tip) (b := band (next i)) (c := band i)
      (by simp [tip,band]) (by simp [tip,band]) n.symm
      (.inl (.peak _)) (.inr (.ledge _)) (.inr (.peak _)) ?_
    intro v
    simp [← cycle_has,cycle]

end VertexDecision.DiskSection.ShortBand
