import VertexDecision.UniversalRoofRules
import VertexDecision.UniversalSouthPlatform
import VertexDecision.UniversalFlipSphere
import VertexDecision.UniversalWideTimeStripTime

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

variable {c : A.StripCore}

private theorem count_cast {X : Type} {a b : Fintype X} {p : X → Prop} :
    @Flags.mass X a p = @Flags.mass X b p := by rw [Subsingleton.elim a b]

local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "CorePts" => CoreV (Low (R:=R)) A.WallIndex A.Bottom c.sel
local notation "OldF" => CoreF U A.WallIndex c.sel
local notation "SetOf" => Expansion CorePts OldF Disk

private theorem resized {X : Type} {a b : Fintype X} {m : ℕ} {p : X → Prop}
    (h : @Flags.mass X a p ≤ m) : @Flags.mass X b p ≤ m := by
  rwa [Subsingleton.elim b a]

theorem write_packet {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3} (flex : c.Flexible) (valid : ShortBand.Global c.M c.q Wall (rimPos c.sel c.p) c.rank b g W)
    (sched : c.Scheduled c.allowance b) (seats : c.ShortSeats b g)
    (privateStart : ∀ k, A.pin k ≠ A.plates.start)
    (tall : ∀ d, c.t ≤ b.t d)
    (priority : g = A.strip.scheme c.sel b.sort)
    {n : ℕ} (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ n)
    {C : R → V2} (op : c.Opening (StripCore.margin A C)) (metric : A.congruent C (outlineFloor c.p))
    {task : Prop} (read : A.Paper C → task)
    (yes : task → ∃ y t, A.Clean C y ∧ StripCore.South A y t)
    {e : SetOf} (full : Full e) (eq : Alg.embed ∘ coord e = (shortened c.sel c.p b g W))
    (rows : ∀ i j, j ∈ cornerList e i ↔ (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) i j) :
    ∃ P : Instance, (extension e).Represents P ∧ P.smallPlates n ∧
      Fintype.card P.F + Fintype.card P.N + 5253 = 15057 * Fintype.card R ∧
      ∀ policy, OrdinaryPolicy.Models P policy task := by
  subst g
  let g := A.strip.scheme c.sel b.sort
  obtain ⟨pos,scaled⟩ := cleared full
  rw [eq] at scaled
  let u := (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g)
  let j := (A.strip.shortEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g)
  let y := ETR.spatial ∘ integer e
  have sphere : PolyhedralSphere (FaceOn y u) y u j := by
    unfold y
    rw [scaled]
    exact Dilation.sphere pos (StripCore.short_realized valid)
  let P : Instance := ⟨_,_,inferInstance,inferInstance,integer e,u,j⟩
  have deg := A.exactly_twenty_five A.sideLabel c.sel c.order b.sort c.ready.hits
  have sides : ∀ i, Flags.mass (P.uses i) ≤ max n 8 := fun i =>
    resized (A.strip.short_size A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g n plates i)
  have bounds : (∀ v, Flags.mass (P.adj v) ≤ 25) ∧ (∃ v, Flags.mass (P.adj v) = 25) := by
    constructor
    · intro v
      rw [neighbors sphere]
      exact resized (deg.1 v)
    obtain ⟨v,hv⟩ := deg.2
    refine ⟨v,?_⟩
    rw [neighbors sphere]
    exact count_cast.trans hv
  refine ⟨P,written full rows sphere,⟨sphere,sides,bounds⟩,A.short_total c.sel,?_⟩
  have write : task → ∀ m : OldF → Branches.FaceTriple, StripSign.Cap.Pins.CoreOrder A c.sel c.p m →
      ∃ f : Branches.Start U → V3 → V2, c.Launch m f := by
    intro sol
    obtain ⟨y,t,q,s⟩ := yes sol
    exact op.launch le_rfl metric q s
  obtain ⟨frame,rules⟩ := c.roof_rules flex valid sched seats privateStart tall metric read write sphere pos scaled
  exact fun policy => ⟨frame,fun D f h => (rules D f h policy).symm⟩

end
end VertexDecision.Universal.WideTime

