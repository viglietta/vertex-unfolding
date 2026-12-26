import VertexDecision.UniversalWideTimePolytope
import VertexDecision.UniversalFlip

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

abbrev Reversal (s : Folio) := s.req.job.Post → Bool

def bitrow (b : Bool) : Word := [b]

def reversals {s : Folio} (b : Reversal s) :=
  encodeList ((Scan.order s.req.job.postIndex).map fun i => bitrow (b i))

theorem readReversals {b : ∀ x, Reversal (s x)} (h : Fast w fun x => reversals (b x)) :
    Maps w (fun x => label (s x)) (fun _ => bitrow) b := by
  constructor
  intro B v j i g u
  have r : Rows v (fun x => Scan.order (s (j x)).req.job.postIndex)
      (fun x y => bitrow (b (j x) y)) := h.via j g
  have a := Rows.pick r
    (fun x => Fin.cast (Scan.order_size _).symm ((s (j x)).req.job.postIndex (i x))) u
  apply a.change
  intro x
  simp [Scan.order]
  change bitrow (b (j x) ((s (j x)).req.job.postIndex.symm ((s (j x)).req.job.postIndex (i x)))) = _
  rw [Equiv.symm_apply_apply]

theorem orientTime {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)]
    [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    {a : ∀ i, Cap.Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
    {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
    {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}
    (t : PinsTime w pU pK e a r k) {b : ∀ x, U x → Bool}
    (m : Maps w pU (fun _ => bitrow) b) :
    PinsTime w pU pK e (fun x => (a x).reorient (b x)) r k := by
  refine ⟨t.flags,t.arms,t.panels,t.count,t.root,t.own,?_,t.first,t.last⟩
  constructor
  intro B v j i g u
  have y : Bit v fun x => b (j x) ((a (j x)).owner (i x)) :=
    m.call j _ g (t.own.call j i g u)
  exact (y.branch (t.back.call j i g u) (t.along.call j i g u)).change fun x => by
    rw [Cap.Pins.next_corner]; split <;> rfl

def front {s : Folio} (b : Reversal s) :=
  if b ((pins s).owner (first s)) then (pins s).along (first s) else first s

def adjusted {s : Folio} (b : Reversal s) := ((pins s).reorient b).along (front b)

theorem adjusted_eq {s : Folio} (b : Reversal s) :
    adjusted b = if b ((pins s).owner (first s)) then first s else (pins s).root := by
  cases e : b ((pins s).owner (first s)) <;> simp [adjusted,front,e,Cap.Pins.next_corner,Cap.Pins.stays]
  rfl

theorem freeFront {s : Folio} (b : Reversal s) :
    (∀ i, ((pins s).reorient b).pin i ≠ front b) ∧
    (∀ i, ((pins s).reorient b).pin i ≠ adjusted b) := by
  rw [adjusted_eq,front]
  split
  · exact ⟨(free s).2,(free s).1⟩
  exact free s

def flipped {s : Folio} (b : Reversal s) :=
  ((pins s).reorient b).withRoot (adjusted b) (freeFront b).2

theorem privateSide {s : Folio} (b : Reversal s) :
    ∀ i, (flipped b).pin i ≠ (flipped b).plates.start :=
  ((pins s).reorient b).unpinned _ (freeFront b).1 (freeFront b).2

theorem flippedT (t : Fast w fun x => readout (s x)) {b : ∀ x, Reversal (s x)}
    (m : Maps w (fun x => label (s x)) (fun _ => bitrow) b) :
    PinsTime w (fun x => label (s x)) (fun x => joint (s x)) (fun x => name (s x))
      (fun x => flipped (b x)) (fun x => rank (s x)) (fun x => (s x).req.job.strutIndex) := by
  have z := orientTime (pinsT t) m
  refine ⟨z.flags,z.arms,z.panels,z.count,?_,z.own,z.along,z.first,z.last⟩
  have y : Bit w fun x => b x ((pins (s x)).owner (first (s x))) :=
    m.get ((pinsT t).own.get (firstT t))
  apply (y.branch (firstT t) (rootT t)).change
  intro x
  change _ = name (s x) (adjusted (b x))
  rw [adjusted_eq]
  split <;> rfl


end VertexDecision.Universal.WideTime
