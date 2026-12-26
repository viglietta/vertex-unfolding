import VertexDecision.UniversalWideBase
import VertexDecision.UniversalProngUpdate
import VertexDecision.UniversalStationTimeMachine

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



open Stamp (oldFace oldPoint paint Ordered)
variable {q : Job} {u : ℤ} {L : ℚ} {flag : Fin q.a.n → Bool}
  (b : Fabric.Links q.a.D u flag) (hu : 0 < u) (big : (40000:ℚ) ≤ L)
  (sense : Fin q.a.n → Bool) (rest : ∀ i, flag i = false → Wide.Outline q.a.D u i)
  (a : Sound q.a.D) (t : q.a.D.graph.Tree) (c : Exclusive.Clear q.a.D.pins)
  (run : ∀ w, flag (Decor.main q.flip w false) = true)
  (order : ∀ i h, Ordered (b.part i h))

def Complete (q : Job) (u : ℤ) (flag : Fin q.a.n → Bool)
    (rest : ∀ i, flag i = false → Wide.Outline q.a.D u i) (r : BaseData q) : Prop :=
  (∀ i (e : flag i = false), (r.rim i).map real2 = (rest i e).rim) ∧
    ∀ p j (e : flag (oldFace q p j) = false), real2 (r.main p j) =
      atCorner (rest (oldFace q p j) e).origin (Lattice.unit u)⁻¹ (oldPoint q p j)

theorem passive (i : Fin q.a.n) (e : flag i = false) :
    Wide.sheet b hu big sense rest i = rest i e := by simp [Wide.sheet,e]

include order in
theorem matched (r : BaseData q) (k : Complete q u flag rest r) :
    (paint q a flag sense L r).Matches
      ((Wide.rims b hu big sense rest a t c q.flip run).base c) := by
  constructor
  · intro i
    change (if flag i then Stamp.outline (q.a.D.corners i) (sense i) L else r.rim i).map real2 =
      (Wide.sheet b hu big sense rest i).rim
    by_cases e : flag i = false
    · rw [passive b hu big sense rest i e,ite_eq_right (Bool.eq_false_iff.mp e)]
      exact k.1 i e
    have e : flag i = true := by cases l : flag i <;> exact (by first | rfl | exact (e l).elim)
    rw [ite_eq_left e,(Wide.live b hu big sense rest i e).1]
    exact Stamp.outline_eq hu (order i e) (sense i) L
  rintro (⟨p,j⟩|⟨w,j⟩)
  · let i := oldFace q p j
    let z := oldPoint q p j
    change real2 (if flag i then Stamp.socket (q.a.D.corners i) (sense i) L z none
      else r.main p j) = atCorner (Wide.sheet b hu big sense rest i).origin (Lattice.unit u)⁻¹ z
    by_cases e : flag i = false
    · rw [passive b hu big sense rest _ e,ite_eq_right (Bool.eq_false_iff.mp e)]
      exact k.2 p j e
    have e : flag i = true := by cases l : flag i <;> exact (by first | rfl | exact (e l).elim)
    rw [ite_eq_left e,(Wide.live b hu big sense rest i e).2]
    have m : (i,z) ∈ Exclusive.slots q.a.D.pins := Decor.used _ (p,j)
    exact Stamp.old_eq hu (order i e) (sense i) big (b.picked i e z m)
  let i := Decor.main q.flip w false
  change _ = b.side sense L i (Decor.anchor a w) j
  rw [Fabric.Links.side,dite_eq_left (run w)]
  exact Stamp.side_eq hu (order i (run w)) (sense i) L (Decor.anchor a w) j

end VertexDecision.Universal.WideTime
