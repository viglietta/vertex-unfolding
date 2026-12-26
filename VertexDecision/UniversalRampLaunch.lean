import VertexDecision.UniversalRampFiller

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Branches Flare Outline DiskSection Cap.Links
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option Elab.async false

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore)
local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Cut" => splitEdge A.sideLabel c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "Peg" => A.strip.pin A.sideLabel c.sel c.order c.p Parameters.tipIndex c.which
local notation "Core" => CoreF U A.WallIndex c.sel

local notation "StartFace" => Branches.initial Wall Cut
local notation "Exit" => (fun (i : Bool) => Peg (Cut,i))
local notation "Print" => (fun (f : Start U → V3 → V2) (i : Start U) => polygon (StartFace i) (f i))
local notation "Base" => (fun (x : R) => outlineFloor c.p (A.point x))

def rootPin {U K R : Type} (A : Pins U K R) (i : Bool) : R :=
  if i then A.root else A.plates.start

def ramp (f : Start U → V3 → V2) : Set V2 :=
  ⋃ i, Print f i

structure Launch (m : Core → FaceTriple) (f : Start U → V3 → V2) : Prop where
  rigid : ∀ i a b, StartFace i a → StartFace i b → sq2 (f i a-f i b) = sq3 (a-b)
  direct : ∀ i, (m (coreStart Cut i)).positive (f i)
  original : ∀ k,
    let p := Base (A.pin (.inl k))
    let i : Start U := .inl (A.graph.left k)
    let j : Start U := .inl (A.graph.right k)
    f i p = f j p ∧ Print f i ∩ Print f j = {f i p}
  separate : ∀ i j, i ≠ j → ¬ A.graph.Adj i j → Disjoint (Print f (.inl i)) (Print f (.inl j))
  foot : ∀ b,
    let p := Base (rootPin A b)
    let i : Start U := .inl (A.owner A.root)
    let j : Start U := .inr b
    StartFace i p ∧ StartFace j p ∧ f i p = f j p ∧ Print f i ∩ Print f j = {f i p}
  detached : ∀ i b, i ≠ A.owner A.root → Disjoint (Print f (.inl i)) (Print f (.inr b))
  apart : Disjoint (Print f (.inr false)) (Print f (.inr true))
  edge : ∀ b, StartFace (.inr b) (Exit b)
  privateExit : ∀ b i, f (.inr b) (Exit b) ∈ Print f i → i = .inr b
  distinct : f (.inr false) (Exit false) ≠ f (.inr true) (Exit true)
  support : Cell.Almost (c.ramp f) (f (.inr false) (Exit false)) (f (.inr true) (Exit true))
    (DiskArms.tilt c.M)
  size : ∀ b i x, StartFace i x → sq2 (f i x - f (.inr b) (Exit b)) ≤ c.allowance^2

end
end VertexDecision.Cap.Pins.StripCore
