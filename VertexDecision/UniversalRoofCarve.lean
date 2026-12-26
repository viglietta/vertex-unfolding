import VertexDecision.UniversalRoofRename
import VertexDecision.UniversalWideTimeCarve

noncomputable section
namespace VertexDecision.Universal.WideTime
open Flare DiskSection Cap Cap.Outline Cap.Pins FrameRecover Variants
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
set_option Elab.async false
variable {U K R : Type} [Fintype R] [Fintype U] [Fintype K] {A : Pins U K R}

variable {sel : Nonroot A.strip.root → Fin 3} {d : Slip A sel} {task : Prop}

local notation "CorePts" => CoreV (Low (R:=R)) A.WallIndex A.Bottom sel

theorem Roster.policy (h : Roster A d task) (flex : h.core.Flexible)
    {n : ℕ} (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ n)
    (l : List CorePts) (all : ∀ i, i ∈ l)
    {C : R → V2} (op : h.core.Opening (StripCore.margin A C))
    (metric : A.congruent C (outlineFloor h.core.p))
    (privateStart : ∀ k, A.pin k ≠ A.plates.start)
    (read : A.Paper C → task)
    (yes : task → ∃ y t, A.Clean C y ∧ StripCore.South A y t) :
    let W := stage d (cuts A.strip A.sideLabel sel h.order d.printer.order) l
    Full W ∧ ∃ P : Instance, (extension W).Represents P ∧ P.smallPlates n ∧
      Fintype.card P.F + Fintype.card P.N + 5253 = 15057 * Fintype.card R ∧
      ∀ policy, OrdinaryPolicy.Models P policy task := by
  let g := cuts A.strip A.sideLabel sel h.order d.printer.order
  obtain ⟨b,sort,sched,tall,v,shots⟩ := h.readyPacketT g
  obtain ⟨full,eq,rows⟩ := h.carve all sort v shots
  obtain ⟨f,seats⟩ :=
    seat_table A.strip A.sideLabel sel h.order d.printer.order Parameters.tipIndex h.which
      A.tile_count h.core.ready.hits h.core.tree
  have assigned : h.core.ShortSeats b g := by
    refine ⟨f,?_⟩
    rw [sort]
    exact seats
  have pr : g = A.strip.scheme sel b.sort := by
    rw [sort]
    rfl
  exact ⟨full,write_packet (c:=h.core) flex v sched assigned privateStart tall pr plates op metric
    read yes full eq rows⟩

end
end VertexDecision.Universal.WideTime

