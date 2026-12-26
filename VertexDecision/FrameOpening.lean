import VertexDecision.FrameDeep
import VertexDecision.Cladding
noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Patch Slice Separation Filter _root_.Topology
open scoped Classical
variable {V T P B U : Type} {r : T} {sel : Nonroot r → Fin 3}
variable {L : Outline V T P} {special : P} {order : Ordinary P sel → Bool}
variable {v : Corner V T P → V3}

theorem roof_outside (L : Outline V T P) (special : P) (i : Raw T P) (d : Old T P) :
    ¬ marks (L.roof special i) ⊆ hole V d := by
  intro h
  have c := h (show (L.roof special i).c ∈ _ from by simp [marks])
  have a := h (show Sum.inr (L.roof special i).a ∈ _ from by simp [marks])
  have same (g : Cap.High T P) (x : Sum.inr g ∈ hole V d) : g.2 = d := by
    simp only [hole,Set.mem_insert_iff,Set.mem_singleton_iff,Sum.inr.injEq] at x
    rcases x with rfl|rfl|rfl <;> rfl
  have e := same _ a
  rcases i with j|j|⟨k,b,p⟩
  · simp [roof,sector,hole] at c
  · by_cases y : L.mate j = j
    · obtain ⟨x,rfl⟩ := (L.fixed _).mp y
      simp [L.roof_wall,exitFan,hole] at c
    simp [L.roof_flip special y,flip,hole] at c
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) k with rfl|rfl|rfl
  · simp only [roof,notch,entryFan] at c e
    split at c
    · next h =>
      simp only [ite_eq_left h] at e
      have bad := (same _ c).trans e.symm
      simp [hub,slot,interior,first] at bad
    simp [hole] at c
  all_goals
    have bad := (same _ c).trans e.symm
    cases b <;> simp [roof,notch,hub,slot,interior,first,second] at bad

theorem hole_outside (L : Outline V T P) (special : P) (i : Raw T P) (d : Old T P) :
    ¬ hole V d ⊆ marks (L.roof special i) := by
  intro h
  let x (k : Fin 3) : Corner V T P := .inr (k,d)
  have m (k) : x k ∈ hole V d := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) k with rfl|rfl|rfl <;> simp [x,hole]
  apply L.roof_outside special i d
  intro y hy
  exact Triangle.cover (τ := L.roof special i) (x := x 0) (y := x 1) (z := x 2)
    (h (m 0)) (h (m 1)) (h (m 2)) (by simp [x]) (by simp [x]) (by simp [x]) y hy

variable {low : V → V2} {u : Side T → V2} {mouth : Bool → P → Bool → V2} {N : Bool × P → V2}
    {δ : ℝ}

theorem Overlay.opening (o : L.Overlay special low u mouth N δ v) (i : Raw T P) (d : Old T P) :
    Meet (flatPlan v) (marks (L.roof special i)) (hole V d) := by
  rw [o.projection]
  exact (o.court.all o.streets (L.roof_carrier special _) (L.hole_carrier special _)).squeeze_map o.positive

theorem Overlay.span (o : L.Overlay special low u mouth N δ v) (i : Raw T P) :
    Span v (marks (L.roof special i)) := ⟨_,_,_,rfl,o.orient i false⟩

end VertexDecision.Cap.Outline
