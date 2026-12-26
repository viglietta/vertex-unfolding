import VertexDecision.MarkFan

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Plane Cell Separation
open scoped Classical


namespace Blueprint
variable (g : Blueprint)

def endPoint (m : Row) (i : Fin 3) : V3 :=
  if m = 2 ∧ i = 0 ∧ g.mixed then g.mark 2 else g.raw 0 (ray m i)

theorem uniform (p : Rates) (e : p = fun _ _ => 1) (m : Row) (i : Fin 3) (t : ℝ) :
    g.rim p t 0 m i = mix (g.mark m) (g.endPoint m i) t := by
  subst p
  simp only [rim,tip,endPoint,mark,clipRate]
  simp only [show (m = 2 ∧ i = 0 ∧ g.mixed) = (g.mixed ∧ m = 2 ∧ i = 0) by apply propext;tauto]
  split
  · rename_i h
    rw [h.2.1]
    ext <;> simp [mix] <;> ring
  simp

theorem mixed_W (e : g.mixed) : g.W 0 = g.D := by simp [W,wDepth,e,mix]
theorem mixed_Z (e : g.mixed) : g.Z 0 = g.D := by simp [Z,zDepth,e,g.mixed_W e,mix]

theorem end_tri
    (f : Fan (xy g.D) (xy g.A) (xy g.B) (xy g.C) ∨ Fan (xy g.D) (xy g.B) (xy g.A) (xy g.C))
    (m : Row) :
    Cell.turn (xy (g.endPoint m 0)) (xy (g.endPoint m 1)) (xy (g.endPoint m 2)) ≠ 0 := by
  have hu : Along (xy g.D) (xy g.A) (xy g.U) := between_mix _ _ g.cuts.u
  have hv : Along (xy g.D) (xy g.B) (xy g.V) := between_mix _ _ g.cuts.v
  have hx : Along (xy (g.W 0)) (xy g.U) (xy (g.X 0)) := between_mix _ _ g.cuts.x
  have hy : Along (xy (g.W 0)) (xy g.V) (xy (g.Y 0)) := between_mix _ _ g.cuts.y
  have z := (by decide : ∀ m : Row, m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4) m
  by_cases e : g.mixed
  · rw [g.mixed_W e] at hx hy
    rcases f with f|f
    · obtain ⟨i,j,k,l,n⟩ := middle f hu hv hx hy
      rcases z with rfl|rfl|rfl|rfl|rfl <;>
        simp [endPoint,e,mark,raw,ray,g.mixed_Z e] <;> assumption
    · obtain ⟨i,j,k,l,n⟩ := middle f hv hu hy hx
      have t := oppose k
      rcases z with rfl|rfl|rfl|rfl|rfl <;>
        simp [endPoint,e,mark,raw,ray,g.mixed_Z e] <;> assumption
  have hw : Along (xy g.D) (xy g.C) (xy (g.W 0)) := by
    rw [W,wDepth,ite_eq_right e]
    exact between_mix _ _ g.cuts.w
  have hz : Along (xy (g.W 0)) (xy g.C) (xy (g.Z 0)) := by
    rw [Z,zDepth,ite_eq_right e]
    exact between_mix _ _ g.cuts.z
  rcases f with f|f
  · obtain ⟨i,j,k,l,n⟩ := all_high f hu hv hw hx hy hz
    rcases z with rfl|rfl|rfl|rfl|rfl <;> simp [endPoint,e,raw,ray] <;> assumption
  obtain ⟨i,j,k,l,n⟩ := all_high f hv hu hw hy hx hz
  have t := oppose k
  rcases z with rfl|rfl|rfl|rfl|rfl <;> simp [endPoint,e,raw,ray] <;> assumption

theorem uniform_tri (p : Rates) (e : p = fun _ _ => 1) (m : Row) {t : ℝ} (d : t ≠ 0)
    (f : Fan (xy g.D) (xy g.A) (xy g.B) (xy g.C) ∨ Fan (xy g.D) (xy g.B) (xy g.A) (xy g.C)) :
    Cell.turn (xy (g.rim p t 0 m 0)) (xy (g.rim p t 0 m 1)) (xy (g.rim p t 0 m 2)) ≠ 0 := by
  have scale (u a b c : V3) :
      Cell.turn (xy (mix u a t)) (xy (mix u b t)) (xy (mix u c t)) =
        t^2 * Cell.turn (xy a) (xy b) (xy c) := by
    simp [Cell.turn,det,xy,mix]
    ring
  rw [g.uniform p e,g.uniform p e,g.uniform p e,scale]
  exact mul_ne_zero (pow_ne_zero _ d) (g.end_tri f m)

theorem triple {α : Type} (x : Fin 3 → α)
    (a : x 0 ≠ x 1) (b : x 0 ≠ x 2) (c : x 1 ≠ x 2) :
    Function.Injective x := by
  intro i j e
  have all := (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2)
  rcases all i with rfl|rfl|rfl <;> rcases all j with rfl|rfl|rfl <;> first
    | rfl | exact (a e).elim | exact (b e).elim | exact (c e).elim
    | exact (a e.symm).elim | exact (b e.symm).elim | exact (c e.symm).elim

theorem end_span (apart : Function.Injective (fun m => (g.mark m).1))
    (sep : ∀ m i, (g.mark m).1 ≠ (g.raw 0 (.inl i)).1) (m : Row) :
    Function.Injective (fun i => (g.endPoint m i).1) := by
  have main (a b : Row) (q : a ≠ b) : (g.mark a).1 ≠ (g.mark b).1 := apart.ne q
  rcases (by decide : ∀ m : Row, m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4) m with
    rfl|rfl|rfl|rfl|rfl
  · exact triple _ (main 1 2 (by decide)) (main 1 4 (by decide)) (main 2 4 (by decide))
  · exact triple _ (sep 3 0).symm (sep 0 0).symm (main 3 0 (by decide))
  · by_cases e : g.mixed
    · have u : g.endPoint 2 0 = g.mark 2 := by simp [endPoint,e]
      apply triple
      · rw [u];exact main 2 0 (by decide)
      · rw [u];exact main 2 4 (by decide)
      exact main 0 4 (by decide)
    have u : g.endPoint 2 0 = g.C := by simp [endPoint,e,ray,raw]
    apply triple
    · rw [u];exact (sep 0 2).symm
    · rw [u];exact (sep 4 2).symm
    exact main 0 4 (by decide)
  · exact triple _ (sep 1 1).symm (sep 4 1).symm (main 1 4 (by decide))
  exact triple _ (main 3 2 (by decide)) (main 3 0 (by decide)) (main 2 0 (by decide))

theorem uniform_span (p : Rates) (e : p = fun _ _ => 1) (m : Row) {t : ℝ} (d : t ≠ 0)
    (apart : Function.Injective (fun m => (g.mark m).1))
    (sep : ∀ m i, (g.mark m).1 ≠ (g.raw 0 (.inl i)).1) :
    Function.Injective (fun i => (g.rim p t 0 m i).1) := by
  intro i j r
  simp only [g.uniform p e,mix,Prod.fst_add,Prod.smul_fst,smul_eq_mul] at r
  exact g.end_span apart sep m (mul_left_cancel₀ d (add_left_cancel r))

end Blueprint

end VertexDecision.Cap.Patch
