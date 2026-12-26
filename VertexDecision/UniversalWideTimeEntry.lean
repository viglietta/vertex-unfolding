import VertexDecision.UniversalShearRise
import VertexDecision.UniversalWideTimeRunway
import VertexDecision.UniversalWideTimeAnchor
import VertexDecision.UniversalRampFront

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.WideTime
open Cap Cap.Plates
open VertexMachine.Param.PinsTime (side tok)
open VertexMachine.Board (prod)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Cap Cap.Outline Cap.Pins Flare DiskSection
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1100000
variable {U K R : Type} [Fintype R] [Fintype U] [Fintype K]
    {A : Pins U K R} {sel : Nonroot A.strip.root → Fin 3}

open Branches Cap.Links
variable {d : Slip A sel} {task : Prop} (h : Roster A d task)

local notation "Disk" => UnitDisk A.WallIndex sel
local notation "Graph" => A.strip.structureGraph A.sideLabel h.G sel h.order
local notation "Cut" => splitEdge A.sideLabel sel
local notation "Wall" => A.strip.coreFace A.sideLabel sel h.order A.stripBase A.tile_count h.core.p


open StripCore Cap.Pins.Parameters

theorem admission {M : R → Tilt.P2} {F : U → Tilt.P2} {w : U → ℝ}
    {H ε d B : ℝ} (c : A.StripCore)
    {o : Ordinary A.WallIndex c.sel → Bool}
    (l : Redrawn.Cap.Pins.Landing A M F w c.sel o c.p H ε d)
    (tall : 4*(B+1) ≤ H-(A.solid M F d (A.point A.root)).2.2)
    (rise : 4*ε < (A.solid M F d (A.point A.root)).2.2 -
      (A.solid M F d (A.point A.plates.start)).2.2) :
    outlineFloor c.p = A.solid M F d ∧ c.Opening B := by
  obtain ⟨D,h,r,v,C,e,b,a,u,s,p,j,y⟩ := l
  subst H
  refine ⟨?_,?_,?_⟩
  · rw [y]
    rfl
  · intro i
    rw [y]
    exact StripSide.Cap.Pins.Parameters.plate (order:=c.order) (pos:=A.solid M F) (d:=d)
      (v:=v) (C:=C) i
  intro mk good f
  rw [y] at good ⊢
  exact StripCore.starting_template (which:=c.which) (order:=c.order) (C:=C)
    b a u ⟨s.low,s.post⟩ p (j.le.trans (by norm_num)) tall rise mk good f

attribute [local instance] Scan.diskDE Scan.edgeDE
attribute [local instance 2000] Scan.ordWalls Scan.ordDisks
open Cap.Patch

variable [DecidableEq R] [DecidableEq U] [DecidableEq K]
    (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    {task : Prop} {n b : ℕ} {C M : R → Tilt.P2} {F : U → Tilt.P2} {w : U → ℝ}


omit [DecidableEq R] [DecidableEq U] [DecidableEq K] in
theorem stated_gate {M C : R → Tilt.P2} {F : U → Tilt.P2} {w : U → ℝ}
    {d : ℝ} {z : Dyadic.Scale} (c : A.StripCore)
    {o : Ordinary A.WallIndex c.sel → Bool}
    (l : Redrawn.Cap.Pins.Landing A M F w c.sel o c.p z.H z.ε d)
    (safe : 4*(z.ε:ℝ) < (A.solid M F d (A.point A.root)).2.2 -
        (A.solid M F d (A.point A.plates.start)).2.2 ∧
      4*(StripCore.margin A (Tilt.real2 ∘ C)+1) ≤ (z.H:ℝ)-(A.solid M F d (A.point A.root)).2.2)
    (same : ∀ z, A.congruent (Tilt.real2 ∘ C) (A.solid M F z)) :
    A.congruent (Tilt.real2 ∘ C) (outlineFloor c.p) ∧
      c.Opening (StripCore.margin A (Tilt.real2 ∘ C)) := by
  have y := admission c l safe.2 safe.1
  refine ⟨?_,y.2⟩
  rw [y.1]
  exact same d

theorem Roster.gate
    (data : A.RawData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b)
    (z : Roster A (Redrawn.Scan.printed A r k C M F n b) task)
    (up : (A.solid M F 0 (A.point A.plates.start)).2.2 < (A.solid M F 0 (A.point A.root)).2.2) :
    A.congruent (Tilt.real2 ∘ C) (outlineFloor z.core.p) ∧
      z.core.Opening (StripCore.margin A (Tilt.real2 ∘ C)) := by
  have l := Redrawn.Scan.land_roof r k data capacity
    (Redrawn.Scan.routes_ok A r k).2 (Redrawn.Scan.routes_ok A r k).1
  exact stated_gate (C:=C)
    (z:=(Scan.compile A r k C M F n b).head)
    (d:=Sampling.tick (precision (fixedBits n b) b) 3) (w:=w) (M:=M) (F:=F) z.core (o:=(Redrawn.Scan.roof A r k C M F n b (Redrawn.Scan.marks A r k)).order) l (Shear.rise data capacity r k up) data.same

end

end VertexDecision.Universal.WideTime
