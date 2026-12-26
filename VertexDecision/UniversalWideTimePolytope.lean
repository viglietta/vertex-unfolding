import VertexDecision.UniversalWideTimeProfile
import VertexDecision.UniversalWideSphere

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.WideTime
open Flare Trace Trace.Build Tilt Fabric
open VertexDecision.Array (Equation)
open Decor (Weld Sound)
open Decor.Time (BaseData Job Request)
open Printer
open VertexDecision.Universal.Lattice.Time.SourceTable (scale pos scaleT)
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false



open VertexMachine.Param (Names named Maps PinsTime)
open VertexMachine.Board (Given)
variable {A B : Type} {w : A → Word} {v : B → Word} {s : A → Folio}

def problem (x : Word) := ∃ v, (Binary.parse x).2.eval v

theorem size (b : Bool) (x : Word) (i : (source b x).req.job.Post) :
    ((source b x).kit.list i).length ≤ 18 := by
  cases b
  · exact (Manufacture.small x i).trans (by decide)
  exact (Wide.small x i).trans (by decide)

theorem extract (b : Bool) (x : Word) (f) (p : (source b x).kit.Placed f) :
    problem x := by
  cases b
  · exact Manufacture.sound x p
  exact Wide.sound x p

theorem choice (b : Bool) (x : Word) {P : (source b x).kit.pins.Ancestry}
    {C : (source b x).kit.Flag → P2} {r : (source b x).req.job.Post → ℝ}
    (fit : (source b x).kit.Scaled (real2 ∘ C)) (proto : Cap.Pins.Prototype P C r)
    (yes : shows (source b x) (problem x)) :
    ∃ c : Projection (source b x), valid c (problem x) :=
  availableProjection (P:=P) fit proto (size b x) yes (extract b x)

theorem fromProfiles (x : Word) {g : Wide.Profiles (TileTime.configured x)}
    (ok : Wide.Works (ample x) (TileTime.configured x) g)
    (yes : shows (source true x) (problem x)) :
    ∃ c : Projection (source true x), valid c (problem x) := by
  obtain ⟨P,C,w,fit,proto⟩ := Wide.lift x ok
  exact choice true x (P:=P) (C:=C) (r:=w) fit proto yes

abbrev Input (b : Bool) := Σ x : Word, Projection (source b x)

def supplyRows (b : Bool) (r : Input b) := pairWords r.1 (projectionRows r.2)

theorem supplyT (b : Bool) :
    Fast (supplyRows b) fun r => Binary.table (table r.2) := by
  have u := Fast.self (supplyRows b)
  exact tableT (s:=fun r : Input b => source b r.1) (c:=Sigma.snd)
    ((sourceT b).via Sigma.fst (left u)) (right u)

theorem supplied (b : Bool) :
    ∃ (M : Machine) (d j : ℕ), ∀ y : Word, ∃ t tape,
      t ≤ powerBound d j y.length ∧ runInput M t y = some (true,tape) ∧
      ∀ x (c : Projection (source b x)), y = pairWords x (projectionRows c) →
        tape.output = Binary.table (table c) ∧
        (valid c (problem x) → (table c).Describes (problem x)
          (Cap.Pins.finalBits c.bits (measured (source b x))) ∧
          (table c).Small (measured (source b x))) := by
  obtain ⟨M,d,j,h⟩ := singleTape (supplyT b)
  refine ⟨M,d,j,fun y => ?_⟩
  obtain ⟨t,u,v,l,e⟩ := h y
  exact ⟨t,u,v,l,fun x c q => ⟨e ⟨x,c⟩ q,fun a => table_ok a⟩⟩

theorem compiledMachine (b : Bool) (c : ∀ x, Projection (source b x))
    (ok : ∀ x, valid (c x) (problem x)) (run : Fast id fun x => projectionRows (c x)) :
    ∃ (M : Machine) (d j : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound d j x.length ∧ runInput M t x = some (true,tape) ∧
      tape.output = Binary.table (table (c x)) ∧
      (table (c x)).Describes (problem x)
        (Cap.Pins.finalBits (c x).bits (measured (source b x))) ∧
      (table (c x)).Small (measured (source b x)) := by
  obtain ⟨M,d,j,h⟩ := singleTape (tableT (c:=c) (sourceT b) run)
  refine ⟨M,d,j,fun x => ?_⟩
  obtain ⟨t,u,v,l,e⟩ := h x
  exact ⟨t,u,v,l,e x rfl,table_ok (ok x)⟩


end VertexDecision.Universal.WideTime
