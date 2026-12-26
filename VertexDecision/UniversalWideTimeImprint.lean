import VertexDecision.UniversalWideTimeNodeBit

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

open TileTime (roles loaded loadedT)

def schedule : Bool → ∀ x, Fin (Stamp.job x).a.n → Bool
  | true => roles loaded
  | false => roles (TileTime.orient loaded)

theorem scheduleT (k : Bool) : Stamp.Bits id (schedule k) := by
  cases k
  · exact TileTime.sourceT loadedT
  exact loadedT

def computed (k : Bool) (x : Word) := nodeBit (Stamp.job x) (Decor.printed x) (schedule k x)

theorem bitsT (k : Bool) : Maps id (fun x => (Stamp.job x).postName) (fun _ => bitrow) (computed k) :=
  nodeBitT Stamp.jobT Decor.printed Printer.tree (scheduleT k)

def chosen (k : Bool) (x : Word) : Reversal (source k x) :=
  match k with
  | false => Imprint.bit (Manufacture.print x).seat (supply x).height
  | true => Imprint.bit (Wide.data x) (supply x).height

theorem definedBit (k : Bool) (x : Word) (z : Weld (supply x).D) :
    let i := Decor.main (Decor.select x) z false
    let d := (Fabric.printed x).part i (Decor.selected x z).1
    Imprint.negative (d.axes (schedule k x i) (Decor.anchor (Decor.printed x) z)) =
      (schedule k x i ^^ decide (Decor.anchor (Decor.printed x) z =
        ((supply x).D.corners i).tail.headD 0)) :=
  packetSense (Stamp.arranged x _ _) _ _

theorem seatEqual (p : UniversalRun.Data) (d : ℕ) (f : Weld p.D → Bool) (a : Sound p.D)
    {r : Decor.Rims f} {L : ℚ} (s : Decor.Seating r a L) (sense : Fin p.n → Bool)
    (h : ∀ z, let i := Decor.main f z false
      Imprint.negative (s.frame z) =
        (sense i ^^ decide (Decor.anchor a z = (p.D.corners i).tail.headD 0))) :
    Imprint.bit s d = nodeBit ⟨p,d,f⟩ a sense := by
  funext i
  rcases i with i|⟨z,j,i⟩
  · rfl
  exact congrArg (fun b => b ^^ Imprint.localBit d j i.val) (h z)

theorem seatSpecial (x : Word) {r : Decor.Rims (Decor.select x)}
    (s : Decor.Seating r (Decor.printed x) (Printer.span x)) (k : Bool)
    (h : ∀ z, let i := Decor.main (Decor.select x) z false
      s.frame z = ((Fabric.printed x).part i (Decor.selected x z).1).axes
        (schedule k x i) (Decor.anchor (Decor.printed x) z)) :
    Imprint.bit s (supply x).height = computed k x :=
  @seatEqual (supply x) (supply x).height (Decor.select x) (Decor.printed x) r (Printer.span x) s (schedule k x)
    (fun z => (congrArg Imprint.negative (h z)).trans (definedBit k x z))

theorem wideFrame {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {sense : Wire.Sheet u h Q → Bool} (big : 40000 ≤ L) (s : TileTime.Stations L sense)
    (p : PrintOrder (Wire.route u h Q).board) (a : Sound p.data.D) (t : p.data.D.graph.Tree)
    (c : Exclusive.Clear p.data.D.pins) {f : Weld p.data.D → Bool}
    (mode : ∀ w, Decor.rankedRole p Decor.active (Decor.main f w false) = true ∧
      Decor.rankedRole p Decor.active (Decor.main f w true) = false)
    (z : Weld p.data.D) :
    let i := Decor.main f z false
    (Wide.seat big s p a t c mode).frame z =
      (((Fabric.connectors h Q).index p).part i (mode z).1).axes
        (Decor.rankedRole p sense i) (Decor.anchor a z) := rfl

theorem choseWide (x : Word) : chosen true x = computed true x :=
  seatSpecial x (Wide.data x) true
    (wideFrame (sense:=TileTime.loaded x) (ample x) (TileTime.configured x)
      (sourceOrder x) (Decor.printed x) (Printer.tree x) (Decor.unique_slots x)
      (f:=Decor.select x) (Decor.selected x))

theorem choseNarrow (x : Word) : chosen false x = computed false x :=
  seatSpecial x (Manufacture.print x).seat false (fun z => by
    dsimp only [Manufacture.print,Regular.render,Regular.Panel.seat,Fabric.Links.seating,
      Fabric.Links.aligned,Regular.Panel.orient,Manufacture.table,Beam.panel,
      Fabric.printed,schedule,TileTime.roles,Decor.rankedRole,TileTime.orient,TileTime.loaded]
    rw [TileTime.preset_eq]
    rfl)

theorem computedMap (b : Bool) :
    Maps id (fun x i => VertexMachine.key ((Stamp.job x).postIndex i))
      (fun _ => bitrow) (computed b) := by
  constructor
  intro B v j i g k
  have h := ((Decor.Time.postsT Stamp.jobT).via j g).backward
    (i:=fun x => (Stamp.job (j x)).postIndex (i x)) k
  apply (bitsT b).call j i g
  exact h.change fun x => by simp

theorem chosenT (k : Bool) :
    Maps id (fun x => label (source k x)) (fun _ => bitrow) (chosen k) := by
  cases k
  · rw [show chosen false = _ from funext choseNarrow]
    exact computedMap false
  rw [show chosen true = _ from funext choseWide]
  exact computedMap true

theorem writeChoiceT (k : Bool) : Fast id fun x => reversals (chosen k x) := by
  have t := Rows.transform (pagesT (sourceT k))
    (d:=fun x i => bitrow (chosen k x i)) (chosenT k).call
  exact t


end VertexDecision.Universal.WideTime
