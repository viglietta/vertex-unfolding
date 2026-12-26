import VertexDecision.UniversalWideTimePatch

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



open DiskSection
open VertexMachine.Board (Small)
variable {A B : Type} {w : A → Word} {v : B → Word}

def patchCode (p : Patch) :=
  pairWords (VertexMachine.key p.choice)
    (pairWords (encodeList ((List.finRange 3).map fun i => Print.xyz (p.root i)))
      (pairWords (Print.xyz p.tip) (pairWords (Print.xyz p.shift)
        (pairWords (Print.xyz p.hor) (pairWords (Print.xyz p.vert) (Print.xyz p.rise))))))

theorem xyzSum {p q : A → Alg.P} (h : QXYZ w p) (k : QXYZ w q) :
    QXYZ w fun x => p x + q x :=
  ⟨addQ h.x k.x,addQ h.y k.y,addQ h.z k.z⟩

theorem xyzScale {p : A → Alg.P} (r : ℚ) (h : QXYZ w p) :
    QXYZ w fun x => r • p x :=
  ⟨mulQ (Param.constant r) h.x,mulQ (Param.constant r) h.y,mulQ (Param.constant r) h.z⟩

variable {p : A → Patch}

theorem rootPointT (h : Fast w fun x => patchCode (p x)) (i : Fin 3) :
    QXYZ w fun x => (p x).root i := by
  have a : Rows w (fun _ => List.finRange 3) (fun x j => Print.xyz ((p x).root j)) :=
    left (right h)
  have c := Rows.pick a (fun _ => ⟨i.val,by simp⟩) (Len.const i.val)
  apply Print.fromCode
  exact c.change fun _ => by simp

theorem patchChoiceT (h : Fast w fun x => patchCode (p x)) :
    Small w fun x => (p x).choice := Small.fin (left h)

theorem bandT (h : Fast w fun x => patchCode (p x)) (i : ShortBand.Index) :
    QXYZ w fun x => band (p x) i := by
  let z := right (right (right h))
  have sh : QXYZ w fun x => (p x).shift := Print.fromCode (left z)
  have a : QXYZ w fun x => (p x).hor := Print.fromCode (left (right z))
  have b : QXYZ w fun x => (p x).vert := Print.fromCode (left (right (right z)))
  have c : QXYZ w fun x => (p x).rise := Print.fromCode (right (right (right z)))
  apply Print.chooseXYZ (patchChoiceT h)
    (p:=fun g x => let n := ShortBand.node g i
                   (p x).root n.origin + (p x).shift + (n.x : ℚ) • (p x).hor +
                     (n.y : ℚ) • (p x).vert + (n.rise : ℚ) • (p x).rise)
  intro g
  let n := ShortBand.node g i
  exact xyzSum (xyzSum (xyzSum (xyzSum (rootPointT h n.origin) sh) (xyzScale n.x a))
    (xyzScale n.y b)) (xyzScale n.rise c)

theorem patchPointT (h : Fast w fun x => patchCode (p x)) (i : ShortBand.Pt) :
    Fast w fun x => Print.xyz (patchPoint (p x) i) := by
  rcases i with i|(_|i)
  · exact Print.toCode (rootPointT h i)
  · exact left (right (right h))
  exact Print.toCode (bandT h i)


end VertexDecision.Universal.WideTime
