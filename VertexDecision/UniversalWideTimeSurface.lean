import VertexDecision.UniversalWideTimeFlipProfile
import VertexDecision.UniversalWideTimeStripSurface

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


open Cap.Pins FrameRecover Variants
set_option maxHeartbeats 1100000

def represents (s : Folio) (n : ℕ) (task : Prop) (t : Transfer) :=
  t.kit = s ∧ ∃ (P : Instance) (i : s.req.job.Post ↪ P.F),
    (result t).Represents P ∧ P.smallPlates n ∧
    Fintype.card P.F + Fintype.card P.N + 5253 = 15057 * Fintype.card s.kit.Flag ∧
    P.preserves i ∧ (P.selection i ↔ ∃ f, s.kit.Placed f) ∧
    (P.unfolds → task) ∧ ((task → Initial P) → ∀ policy, OrdinaryPolicy.Models P policy task)

theorem transferExists (s : Folio) (b : Reversal s)
    (a : ∃ (P : s.kit.pins.Ancestry) (C : s.kit.Flag → P2) (w : s.req.job.Post → ℝ),
      s.kit.Scaled (real2 ∘ C) ∧ Prototype P C w) {n : ℕ}
    (size : ∀ i, (s.kit.list i).length ≤ n)
    {task : Prop} (back : ∀ f, s.kit.Placed f → task) :
    ∃ t : Transfer, HEq t.mirror b ∧ represents s n task t := by
  obtain ⟨P,C,w,fit,h⟩ := a
  obtain ⟨_,g⟩ := orientedProfile (P:=P) b h
  obtain ⟨_,_,up,metric⟩ := g.space
  obtain ⟨t,S,e,rfl',mb,correct,valid,count,read,keep⟩ := shortenedProjection b up metric size
  have part : S.selection e ↔ ∃ f, s.kit.Placed f := by
    apply read.trans
    apply Iff.trans _ (s.kit.print_iff (scaledMirror b fit))
    exact ⟨fun ⟨z,m⟩ => ⟨z,m.rigid,m.apart,m.pin⟩,fun ⟨z,m⟩ => ⟨z,m.rigid,m.apart,m.pin⟩⟩
  have neg (u : S.unfolds) : task := by
    obtain ⟨d,y⟩ := u
    obtain ⟨f,h,_⟩ := keep d y
    obtain ⟨z,k⟩ := part.mp ⟨f,h⟩
    exact back z k
  refine ⟨t,mb,rfl',S,e,correct,valid,count,keep,part,neg,?_⟩
  intro init policy
  refine ⟨OrdinaryPolicy.has_frame valid.1,?_⟩
  intro G f faith
  exact ⟨fun u => (init u).all valid.1 policy faith,fun ⟨z,k,_⟩ => neg ⟨z,k⟩⟩

theorem wideTransfer (x : Word) (b : Reversal (source true x)) :
    ∃ t : Transfer, HEq t.mirror b ∧ represents (source true x) 12 (problem x) t :=
  transferExists (source true x) b (Wide.prototype x) (Wide.small x) (extract true x)

theorem transferMachine (k : Bool) (n : ℕ) (t : Word → Transfer)
    (p : Fast id (fun x => encoded (t x))) (ok : ∀ x, represents (source k x) n (problem x) (t x)) :
    ∃ (M : Machine) (d j : ℕ), ∀ x : Word, ∃ l tape,
      l ≤ powerBound d j x.length ∧ runInput M l x = some (true,tape) ∧
      tape.output = Binary.table (result (t x)) ∧ represents (source k x) n (problem x) (t x) := by
  obtain ⟨M,d,j,h⟩ := singleTape (assembleT.via t p)
  refine ⟨M,d,j,fun x => ?_⟩
  obtain ⟨l,u,v,r,e⟩ := h x
  exact ⟨l,u,v,r,e x rfl,ok x⟩


end VertexDecision.Universal.WideTime
