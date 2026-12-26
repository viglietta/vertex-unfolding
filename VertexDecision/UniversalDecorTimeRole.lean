import VertexDecision.UniversalDecorTimeMachine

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

variable {A B : Type} {w : A → Word} {v : B → Word}
  {q : A → Job} {m : A → ℕ}
  {p : ∀ x, Key (q x).a.D} {z : ∀ x, Weld (q x).a.D}
  {b : ∀ x, Branch (q x).a.D (q x).d}
  {e : ∀ x, (q x).Strut} {f : ∀ x, (q x).Post}

open Trace Trace.Build Wire Printer
open VertexDecision.Universal.Lattice (Pieces)
open VertexDecision.Array (Equation)
variable {n : A → ℕ} {u : A → ℤ} {hu : ∀ i, 0 < u i}
  {Q : ∀ i, Fin (m i) → Equation (Fin (n i))}

theorem connectorT {i : ∀ x, Frame (u x) (hu x) (Q x)}
    (h : Fast w fun x => frameName (i x)) : Bit w fun x => connector (i x) := by
  apply bySum (i:=i) (c:=fun _ => spineName) (d:=fun _ => extraName)
    (f:=fun _ z => [connector z]) h
  · intro B v j y _ k
    apply bySum (i:=y) (c:=fun _ => gridCode) (d:=fun _ => latticeCode)
      (f:=fun x z => [connector (Q:=Q (j x)) (h:=hu (j x)) (.inl z)]) k
    · exact fun _ _ _ _ => Fast.const [false]
    exact fun _ _ _ _ => Fast.const [true]
  intro B v j y _ k
  apply bySum (i:=y) (c:=fun _ => prod siteCode fun b => [b]) (d:=fun _ => leadName)
    (f:=fun x z => [connector (Q:=Q (j x)) (h:=hu (j x)) (.inr z)]) k
  · intro C a l t _ r
    exact bneg (p:=fun i => (t i).2) (right r)
  exact fun _ _ _ _ => Fast.const [true]

def onPieces (t : Device) := (faces (Pieces t)).filter (part t)

theorem partT {i : ∀ x, Lattice.Parts (Q x)} (h : Fast w fun x => partName (i x)) :
    Bit w fun x => part (i x).1.val.dev (i x).2 := by
  classical
  have dev := devSmall (p:=fun x => (i x).1.val) (left h)
  have all : Rows w (fun x => onPieces (i x).1.val.dev) (fun _ => Lattice.Time.label) :=
    dev.post (fun d => encodeList ((onPieces d).map Lattice.Time.label))
  refine (Rows.member all (fun _ => labelInj) (fun x => (i x).2) (right h)).change fun x => ?_
  simp [onPieces,faces]

theorem activeT {i : ∀ x, Sheet (u x) (hu x) (Q x)} (h : Fast w fun x => Printer.name (i x)) :
    Bit w fun x => active (i x) := by
  apply bySum (i:=i) (c:=fun _ => frameName) (d:=fun _ => partName)
    (f:=fun _ z => [active z]) h
  · exact fun _ _ _ t => connectorT t
  exact fun _ _ _ t => partT t

end VertexDecision.Universal.Decor.Time
