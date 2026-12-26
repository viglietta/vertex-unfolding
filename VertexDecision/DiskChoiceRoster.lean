import VertexDecision.DiskChoiceCertified
import VertexDecision.UniversalWideTimeDraw

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare DiskSection Patch Cap.Links
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option Elab.async false

variable {V T P B U : Type} (L : Outline V T P) (special : P)
    (sel : Nonroot L.root → Fin 3) (order : Ordinary P sel → Bool)
    (pos : CoreV V P B sel → V3) (slotEnd : Bool → P → Fin 3)
    (which : Ordinary P sel → Row → Bool → Bool)

def rowChoice (i : Ordinary P sel) (m : Row) (b : Bool) :=
  if m = 1 then false else which i m b

private def changeAt (chart : Option (Chart P sel)) (i : Ordinary P sel) :=
  match chart with
  | some s => L.changeRow sel order s i
  | none => false

private def endpoint (chart : Option (Chart P sel)) (u : End (SurfaceE P sel)) : V3 :=
  match chart with
  | some s => pos (.inl (.inr (L.address special sel order s slotEnd (L.rowChoice sel which)
      (request u.1 u.2))))
  | none => L.pin special sel order pos slotEnd (L.rowChoice sel which) u

private theorem tag_request (i : Ordinary P sel) (m : Row) (b : Bool) :
    request (r := L.root) (P := P) (Patch.tag m i) b =
      .inr (.inr ((m,b),i)) := by
  rcases (by decide : ∀ m : Row, m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4) m with
    rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem tip (i : Ordinary P sel) (m : Row) (b : Bool) :
    L.pin special sel order pos slotEnd which (Patch.tag m i,b) =
      pos (.inl (L.stamp special sel order i (port m b (which i m b)))) := by
  change pos (.inl (.inr (L.visit special slotEnd sel order which
    (request (Patch.tag m i) b)))) = _
  rw [L.tag_request sel i m b,L.clipped_vertex]
  rfl

private theorem endpoint_row (chart : Option (Chart P sel)) (i : Ordinary P sel)
    (m : Row) (b : Bool) :
    L.endpoint special sel order pos slotEnd which chart (Patch.tag m i,b) =
      pos (.inl (L.stamp special sel order i
        (choicePort (L.changeAt sel order chart i) m b (L.rowChoice sel which i m b)))) := by
  cases chart with
  | none =>
    rw [endpoint,changeAt,choicePort_original]
    exact L.tip special sel order pos slotEnd _ i m b
  | some s =>
    change pos (.inl (.inr (L.address special sel order s slotEnd (L.rowChoice sel which)
      (request (Patch.tag m i) b)))) = _
    rw [L.tag_request sel i m b,L.pad]
    rfl

variable [Fintype P] [Fintype T]
    {C : Walls.Base L.perm B U} {count : Fintype.card T + 2 = Fintype.card (Option P)}
    {M : ℝ}
local notation "Wall" => L.coreFace special sel order C count pos
local notation "Cut" => splitEdge special sel
local notation "Old" => L.pin special sel order pos slotEnd which
local notation "New" => L.endpoint special sel order pos slotEnd which

variable {L special sel order pos slotEnd which}
private theorem BothEnds.support (h : L.BothEnds special sel order C count pos M)
    (p : ∀ e, e ≠ Cut → CopyAt (DiskArms.tilt M) (Wall (Shell.filler e))
      (Old (e,false)) (Old (e,true))) (chart : Option (Chart P sel))
    (e : SurfaceE P sel) (ne : e ≠ Cut) :
    CopyAt (DiskArms.tilt M) (Wall (Shell.filler e))
      (New chart (e,false)) (New chart (e,true)) := by
  have row (m : Row) (i : Ordinary P sel) (a : Patch.tag m i ≠ Cut) :
      CopyAt (DiskArms.tilt M) (Wall (Shell.filler (Patch.tag m i)))
        (New chart (Patch.tag m i,false)) (New chart (Patch.tag m i,true)) := by
    rw [endpoint_row,endpoint_row]
    by_cases one : m = 1
    · subst m
      exact h i (L.changeAt sel order chart i)
    rw [choicePort_other one,choicePort_other one]
    simp only [rowChoice,ite_eq_right one]
    rw [← L.tip special sel order pos slotEnd which i m false,
      ← L.tip special sel order pos slotEnd which i m true]
    exact p _ a
  rcases e with (((i|p₀)|p₀)|(i|i|i))|(i|i)
  · cases chart <;> exact p _ ne
  · cases chart <;> exact p _ ne
  · cases chart <;> exact p _ ne
  · exact row 0 i ne
  · exact row 1 i ne
  · exact row 2 i ne
  · exact row 3 i ne
  exact row 4 i ne

end VertexDecision.Cap.Outline

namespace VertexDecision.Universal.WideTime
open Cap Cap.Outline Cap.Pins Flare DiskSection
open scoped Classical
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
set_option Elab.async false
variable {U K R : Type} [Fintype R] [Fintype U] [Fintype K]
    {A : Pins U K R} {sel : Nonroot A.strip.root → Fin 3}

theorem Roster.flexible {d : Slip A sel} {task : Prop} (h : Roster A d task)
    (a : A.strip.BothEnds A.sideLabel sel h.order A.stripBase A.tile_count h.core.p h.core.M) :
    ∃ z : Roster A d task, z.order = h.order ∧ z.core.Flexible := by
  have b := a.support h.ready.supports
  let z : Roster A d task := { h with
    which := A.strip.rowChoice sel h.which
    ready := {h.ready with supports := b none} }
  exact ⟨z,rfl,fun chart => b (some chart)⟩

attribute [local instance] Scan.diskDE Scan.edgeDE
attribute [local instance 2000] Scan.ordWalls Scan.ordDisks

variable [DecidableEq R] [DecidableEq U] [DecidableEq K]
    (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    {task : Prop} {n b : ℕ} {C M : R → Tilt.P2} {F : U → Tilt.P2} {w : U → ℝ}

theorem prepareFlexible (data : A.RawData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b) :
    ∃ h : Roster A (Redrawn.Scan.printed A r k C M F n b) task,
      h.order = (Redrawn.Scan.roof A r k C M F n b (Redrawn.Scan.marks A r k)).order ∧
      h.core.Flexible := by
  obtain ⟨h,e⟩ := prepareRoster r k data capacity
  have a : A.strip.BothEnds A.sideLabel _ h.order A.stripBase A.tile_count h.core.p h.core.M := by
    rw [e]
    exact Switch.Scan.layout_ok r k data capacity
  obtain ⟨z,f,g⟩ := h.flexible a
  exact ⟨z,f.trans e,g⟩

end VertexDecision.Universal.WideTime
