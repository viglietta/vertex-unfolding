import VertexDecision.UniversalWideTimeSurface
import VertexDecision.UniversalImprintLayout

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

theorem parityAt (n i : ℕ) :
    (List.finRange n).any (fun j => decide (i + j.val + j.val + 1 = n)) =
      decide ((n-i)%2 = 1) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true,List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨j,e⟩
    omega
  intro e
  exact ⟨⟨(n-i)/2, by omega⟩,by dsimp only; omega⟩

theorem parityT {n i : A → ℕ} (m : Len w n) (l : Len w i) :
    Bit w fun x => decide ((n x-i x)%2=1) := by
  have k := Rows.any (VertexMachine.enum m)
    (d:=fun x j => decide (i x + j.val + j.val + 1 = n x))
    (fun {B} {v} a j g t => by
      have r : Len v fun x => i (a x) := l.via a g
      have b : Len v fun x => (j x).val := t
      exact eqNat (((r.add b).add b).add (Len.const 1)) (m.via a g))
  exact k.change fun x => congrArg bitrow (parityAt _ _)

theorem xorT {f g : A → Bool} (a : Bit w f) (b : Bit w g) : Bit w fun x => f x ^^ g x :=
  ((VertexMachine.Board.Small.bit a).prod (VertexMachine.Board.Small.bit b)).post
    (fun p => [p.1 ^^ p.2])

theorem frameSense {p q : Pt} (h : step p q) (b v : Bool) :
    Imprint.negative (Fabric.view h b v) = (b ^^ v) := by
  have a := Trunk.axis h
  simp [sq2,dot2,realPt] at a
  apply Bool.eq_iff_iff.mpr
  cases b <;> cases v <;>
    simp [Imprint.negative,Fabric.view,Plane.det,Fabric.hand,Fabric.across,Fabric.shaft,
      Trunk.transverse,realPt] <;> linarith only [a]

theorem packetSense {u : ℤ} {xs : List XY} {p : Packet u xs} (h : Stamp.Ordered p)
    (b : Bool) (x : XY) :
    Imprint.negative (p.axes b x) = (b ^^ decide (x = xs.tail.headD 0)) := by
  rw [Packet.axes,frameSense,(Stamp.ends h).2]
  rfl

variable {q : A → Job} {sense : ∀ x, Fin (q x).a.n → Bool}

def nodeBit (q : Job) (a : Sound q.a.D) (sense : Fin q.a.n → Bool) : q.Post → Bool
  | .inl _ => false
  | .inr (z,j,i) =>
    let v := Decor.main q.flip z false
    (sense v ^^ decide (Decor.anchor a z = (q.a.D.corners v).tail.headD 0)) ^^
      Imprint.localBit q.d j i.val

theorem nodeBitT (t : Fast w fun x => (q x).input) (a : ∀ x, Sound (q x).a.D)
    (tree : ∀ x, (q x).a.D.graph.Tree) (m : Stamp.Bits w sense) :
    Maps w (fun x => (q x).postName) (fun _ => bitrow)
      (fun x => nodeBit (q x) (a x) (sense x)) := by
  constructor
  intro B v j f g h
  apply bySum (i:=f) (c:=fun _ => VertexMachine.key) (d:=fun x => (q (j x)).branchName)
    (f:=fun x p => bitrow (nodeBit (q (j x)) (a (j x)) (sense (j x)) p)) h
  · intro C u l i r k
    exact Fast.const [false]
  intro C u l i r k
  let o := fun x => j (l x)
  have y := g.via l r
  have ts := t.via o y
  have z : Ix u fun x => (i x).1 := left k
  have side : Bit u fun x => (i x).2.1 := left (right k)
  have index : Ix u fun x => (i x).2.2 := right (right k)
  have owner := Decor.Time.donorT ts z
  have fbit := Stamp.bitT (b:=fun x => sense (o x)) (m.via o y) owner
  have far := Stamp.farT (Stamp.readT ts owner)
    (Stamp.anchorT ts (fun x => a (o x)) (fun x => tree (o x)) z)
  have even := parityT ((Decor.Time.heightT ts).add (Len.const 3)) index
  exact xorT (xorT fbit far) (xorT side even)


end VertexDecision.Universal.WideTime
