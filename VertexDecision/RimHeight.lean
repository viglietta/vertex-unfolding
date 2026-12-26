import VertexDecision.BlueprintHeight

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R] (D : A.Parameters)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3) (δ : ℝ → ℝ)
variable {j : A.Tile} {sel : Nonroot j → Fin 3} (S : A.Design sel)
variable (h ν depth d r : ℝ) (τ : A.Lift sel)

theorem platform_scale (a) :
    D.platform X pos δ S h ν d r a =
      squeeze3 (δ d) (D.platform X pos (fun _ => 1) S h ν d r a) := by
  simp only [platform,peakPos,realize,squeeze3,one_mul]

theorem plan_scale_zero (c) :
    D.facePlan X pos δ S h ν d 0 τ c =
      (D.facePlan X pos (fun _ => 1) S h ν d 0 originLift c).scale (δ d) := by
  simp only [facePlan,nudgeHeight,zero_mul,zero_div,add_zero]
  rw [D.platform_scale X pos δ,D.platform_scale X pos δ,D.platform_scale X pos δ,
    Pattern.scale_build]

theorem real_scale_zero (e) (i) :
    D.realPoint X pos δ S h ν depth d 0 τ e i =
      squeeze3 (δ d) (D.realPoint X pos (fun _ => 1) S h ν depth d 0 originLift e i) := by
  rcases e with e|⟨m,c⟩
  · exact D.platform_scale _ _ _ _ _ _ _ _ _
  rw [realPoint,realPoint,D.plan_scale_zero,Blueprint.scale_rim]

omit [Fintype R] in
theorem ceiling_zero (a) : D.ceiling h 0 a = D.H+h := by
  have g (b p k) : D.markZ h 0 b p k = D.H+h := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) k with rfl|rfl|rfl <;>
      simp [markZ,edgeZ,upperLine,slotPoint,bend,bulge]
  rcases a with ⟨k,(t|p)|p⟩
  · simp [ceiling,upperLine]
  · exact g false p k
  exact g true p k

theorem plan_high (c) : (D.facePlan X pos δ S h ν d 0 τ c).High (D.H+h) := by
  let q := A.plan.arranged A.plates.special sel S.order c
  refine ⟨D.ceiling_zero h q.a,D.ceiling_zero h q.b,?_,?_⟩
  · change q.c.isLeft = false → (D.platform X pos δ S h ν d 0 q.c).2.2 = _
    cases q.c with
    | inl i => intro e; cases e
    | inr i => exact fun _ => D.ceiling_zero h i
  · change D.upperLine h 0 + nudgeHeight (τ c) 0 = _
    simp [upperLine,nudgeHeight]

theorem realPoint_high (e) (i) :
    (D.realPoint X pos δ S h ν depth d 0 τ e i).2.2 = D.H+h := by
  rcases e with e|⟨m,c⟩
  · exact D.ceiling_zero h (i,e)
  exact (D.plan_high X pos δ S h ν d τ c).at_rim _ _ _ _

theorem realPoint_zero (e) (i) :
    D.realPoint X pos δ S h ν depth d 0 τ e i =
      realize (δ d) (D.H+h) (D.reference X pos S h ν depth d e i) := by
  rw [D.real_scale_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · rfl
  exact D.realPoint_high X pos (fun _ => 1) S h ν depth d originLift e i

theorem realPoint_limit (e) (i) :
    Tendsto (fun r => D.realPoint X pos δ S h ν depth d r τ e i) (𝓝 0)
      (𝓝 (realize (δ d) (D.H+h) (D.reference X pos S h ν depth d e i))) := by
  rw [← D.realPoint_zero X pos δ S h ν depth d τ e i]
  exact (D.realPoint_cont S X pos δ h ν depth d τ e i).continuousAt

end VertexDecision.Cap.Pins.Parameters
