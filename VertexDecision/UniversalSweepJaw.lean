import VertexDecision.UniversalSweepLimits

noncomputable section
namespace VertexDecision.Universal.Sweep
open Flare Ten.End Ten.World
open Lock.Plate (StrictSide)
open Trace.Build (Leads)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option Elab.async false

variable {m : ℕ} [NeZero m] {g : Fin m → V2} {w : Fin m → ℝ}
    {b : ℝ} {T : Pose} {o : V2} {S : Set V2} {x y : V2}

variable {d δ : ℝ}

def jawLimit (up left : Bool) : V2 → ℝ :=
  if up then plain (Jaw.rear left) else endAt (Jaw.rear left) 0 Beam.limit

theorem rational_axis (left : Bool) : rational2 (Brace.lip left).v := by
  cases left <;>
    norm_num [Brace.lip,Fabric.view,Fabric.course,Fabric.hand,Fabric.shaft,realPt] <;>
    scalar_closure

theorem jaw (a : Range d δ) (tiny : δ ≤ 1/10000000000) (up left : Bool) :
    Lens.Fits (Brace.jaw d δ up left) 1 (36/25) (jawLimit up left) (Brace.lip left).v ∧
    Leads (Brace.lip left).v (Jaw.rear left) (Lock.Plate.corners (Brace.jaw d δ up left)) := by
  obtain ⟨l,r⟩ := Jaw.both a tiny left
  have q := rational_axis left
  cases up
  · have e : Lock.Plate.corners (Brace.jaw d δ false left) =
        embed (Brace.lip left) (Jaw.rear left) 1 '' Set.range (Jaw.outline d δ left) := by
      rw [Brace.jaw_corners,Jaw.vertices,Brace.board_eq]; rfl
    have k := Jaw.lower_data d δ left
    dsimp only at k
    have t := Jaw.spans a tiny left
    have v := control e l.strict t q l.width
    have f := first t (Brace.lip left) (Jaw.rear left)
    rw [← e,← Brace.board_eq,k.1] at f
    rw [← Brace.board_eq,k.1,k.2.1] at v
    exact ⟨v,f⟩
  have e : Lock.Plate.corners (Brace.jaw d δ true left) =
      embed (Brace.lip left) (Jaw.rear left) 1 '' Set.range (Jaw.upper d δ left) := by
    rw [Brace.jaw_corners,Jaw.vertices,Brace.board_eq]; rfl
  have t : Spans (Jaw.upper d δ left) base := by
    cases left
    · exact upperL_spans a
    exact upperR_spans a
  have k := Jaw.upper_data d δ left
  dsimp only at k
  have v := common e r.strict t q r.width
  have f := first t (Brace.lip left) (Jaw.rear left)
  rw [← e,← Brace.board_eq,k.1] at f
  rw [← Brace.board_eq,k.1] at v
  exact ⟨v,f⟩

end VertexDecision.Universal.Sweep
