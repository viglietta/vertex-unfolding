import VertexDecision.UniversalDecorOrder
import VertexMachine.Pins
import VertexMachine.PrintNetwork

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.Decor.Time
open Cap
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

structure Job where
  a : Data
  d : ℕ
  flip : Weld a.D → Bool

namespace Job

abbrev Post (q : Job) := Face q.a.D q.d
abbrev Strut (q : Job) := Edge q.a.D q.d

def links (q : Job) : Links q.Post q.Strut := graph q.d q.flip
def bits (q : Job) := encodeList ((List.finRange q.a.D.welds.length).map (fun i => [q.flip i]))
def input (q : Job) := pairWords q.a.code (pairWords (rep q.d) q.bits)

end Job

variable {A B : Type} {w : A → Word} {v : B → Word}
  {q : A → Job} {m : A → ℕ}
  {p : ∀ x, Key (q x).a.D} {z : ∀ x, Weld (q x).a.D}
  {b : ∀ x, Branch (q x).a.D (q x).d}
  {e : ∀ x, (q x).Strut} {f : ∀ x, (q x).Post}

theorem dataT (h : Fast w fun x => (q x).input) : Fast w fun x => (q x).a.code :=
  left h

theorem heightT (h : Fast w fun x => (q x).input) : Len w fun x => (q x).d :=
  left (right h)

theorem sizeT (h : Fast w fun x => (q x).input) : Len w fun x => (q x).a.n :=
  changeNat (Rows.size (Rows.via Data.cornersT (fun x => (q x).a) (dataT h)))
    fun _ => List.length_finRange

theorem pinsT (h : Fast w fun x => (q x).input) :
    Rows w (fun x => (q x).a.D.pins) (fun _ => pinCode) :=
  Rows.via Data.pinsT (fun x => (q x).a) (dataT h)

theorem weldsT (h : Fast w fun x => (q x).input) :
    Rows w (fun x => (q x).a.D.welds) (fun _ => weldCode) :=
  Rows.via Data.weldsT (fun x => (q x).a) (dataT h)

theorem buttonsT (h : Fast w fun x => (q x).input) :
    Rows w (fun x => List.finRange (q x).a.D.welds.length) (fun x i => [(q x).flip i]) :=
  right (right h)

theorem flipT (h : Fast w fun x => (q x).input) (u : Ix w z) :
    Bit w fun x => (q x).flip (z x) := by
  refine (Rows.pick (buttonsT h) (fun x => Fin.cast List.length_finRange.symm (z x)) u).change
    fun x => ?_
  simp only [List.get_finRange,Fin.cast_cast,Fin.cast_refl,id_eq]

theorem number_unique {k : ℕ} : Function.Injective (fun i : Fin k => Binary.number i.val) := by
  intro a b h
  dsimp only at h
  have s := Binary.number_ok a.val []
  rw [h,Binary.number_ok] at s
  exact Fin.ext (congrArg Prod.fst (Option.some.inj s)).symm

theorem boundedT {i : ∀ x, Fin (m x)} (k : Len w m)
    (h : Fast w fun x => Binary.number (i x).val) : Ix w i := by
  have rows := Rows.transform (VertexMachine.enum k) (d:=fun _ i => Binary.number i.val)
    fun _ _ _ hi => emitNat hi
  exact changeNat (Source.index rows (fun _ => number_unique) i h)
    fun x => List.idxOf_finRange _

end VertexDecision.Universal.Decor.Time
