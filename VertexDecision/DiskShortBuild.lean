import VertexDecision.DiskShortInteger
import VertexDecision.DiskShortSharp
import VertexDecision.DiskShortRead
import VertexDecision.DiskShortAssign
import VertexDecision.DiskShortSize

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Flare Outline DiskSection
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
set_option Elab.async false

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore)

local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "Pt" => ShortV (Low (R:=R)) A.WallIndex A.Bottom c.sel
local notation "Face" => ShortF U A.WallIndex c.sel
local notation "Uses" => A.strip.shortUses A.sideLabel c.sel c.order
local notation "Edge" => A.strip.shortEdge A.sideLabel c.sel c.order

def ShortSeats (b : Batch Disk) (g : Disk → Fin 3) : Prop :=
  ∃ f : ∀ d, A.strip.Requests A.sideLabel Parameters.tipIndex c.sel c.order c.which d → ShortBand.Index,
    ∀ d, Function.Injective (f d) ∧ ∀ e,
      let k := (A.strip.address A.sideLabel c.sel c.order b.sort Parameters.tipIndex c.which e.val).1
      b.sort d (ShortBand.orig (g d) (f d e)) = k ∧
      b.sort d (ShortBand.orig (g d) (ShortBand.next (f d e))) = k

private theorem change_count {X : Type} {a b : Fintype X} {p : X → Prop} :
    @Flags.mass X a p = @Flags.mass X b p := by rw [Subsingleton.elim a b]

theorem integer25 (n : ℕ) (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ n) :
    ∃ (b : Batch Disk) (g : Disk → Fin 3) (W : Disk → V3) (x : Pt → ETR.Point) (a : ℕ),
      let p := shortened c.sel c.p b g W
      let y := ETR.spatial ∘ x
      let u := Uses b.sort A.stripBase A.tile_count g
      let j := Edge b.sort A.stripBase A.tile_count g
      c.Scheduled c.allowance b ∧ (∀ d, c.t ≤ b.t d) ∧ c.ShortSeats b g ∧
      ShortBand.Global c.M c.q Wall (rimPos c.sel c.p) c.rank b g W ∧
      0 < a ∧ y = Dilation.mul (a:ℝ) p ∧ PolyhedralSphere (FaceOn y u) y u j ∧
      (∀ f, Flags.mass (u f) ≤ max n 8) ∧ (∀ v, Flags.mass (j v) ≤ 25) ∧
      (∃ v, Flags.mass (j v) = 25) ∧
      Fintype.card Face + Fintype.card Pt + 5253 = 15057 * Fintype.card R := by
  obtain ⟨b,sched,defined,exact,large⟩ := c.short_rational_schedule
  let g := A.strip.scheme c.sel b.sort
  choose f alloc using fun d =>
    A.strip.assign_short A.sideLabel c.sel c.order b.sort Parameters.tipIndex c.which
      A.tile_count c.ready.hits c.tree d
  obtain ⟨W,h⟩ := sched.short_global g
  obtain ⟨x,a,pos,eq,sphere⟩ := short_cleared h defined exact
  have degree := A.exactly_twenty_five A.sideLabel c.sel c.order b.sort c.ready.hits
  obtain ⟨v,tight⟩ := degree.2
  refine ⟨b,g,W,x,a,sched,large,⟨f,alloc⟩,h,pos,eq,sphere,?_,?_,⟨v,?_⟩,A.short_total c.sel⟩
  · intro i
    exact change_count.trans_le
      (A.strip.short_size A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g n plates i)
  · intro j
    rw [neighbors sphere]
    exact change_count.trans_le (degree.1 j)
  rw [neighbors sphere]
  exact change_count.trans tight

end
end VertexDecision.Cap.Pins.StripCore
