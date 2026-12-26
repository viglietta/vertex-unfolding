import VertexDecision.UniversalStampPaint

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.Stamp
open Flare Trace Trace.Build Tilt Fabric
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Decor (Weld Sound)
open Decor.Time (Job BaseData Request)
variable {A B : Type} {w : A → Word} {v : B → Word}
    {q : A → Job} {L : A → ℚ} {r : ∀ x, BaseData (q x)}
    {i : ∀ x, Fin (q x).a.n} {p : ∀ x, Decor.Key (q x).a.D} {z : ∀ x, Weld (q x).a.D}
    {flag sense : ∀ x, Fin (q x).a.n → Bool}
    {a : ∀ x, Sound (q x).a.D}

theorem key_label {n : ℕ} : Function.Injective (@weldCode n) :=
  VertexMachine.Board.prod_inj Decor.Time.number_unique Decor.Time.number_unique

theorem key_position {q : Job} (a : Sound q.a.D) (t : q.a.D.graph.Tree)
    (z : Weld q.a.D) :
    (q.a.D.pins.map Decor.pair).idxOf (q.a.D.welds.get z) = (Decor.key a z).val := by
  rw [← Decor.key_match a z]
  have e := List.Nodup.idxOf_getElem (Decor.keys_nodup t) (i:=(Decor.key a z).val)
    (by rw [List.length_map]; exact Fin.isLt _)
  rw [List.getElem_map] at e
  exact e

theorem keyT (h : Fast w fun x => (q x).input) (a : ∀ x, Sound (q x).a.D)
    (t : ∀ x, (q x).a.D.graph.Tree) (k : Ix w z) :
    Ix w fun x => Decor.key (a x) (z x) := by
  have rows : Rows w (fun x => (q x).a.D.pins.map Decor.pair) (fun _ => weldCode) :=
    Rows.map (f:=fun _ => Decor.pair) (Decor.Time.pinsT h)
      (fun _ _ _ e => (left e).pair (left (right e)))
  have word := Rows.pick (Decor.Time.weldsT h) z k
  exact changeNat (Source.index rows (fun _ => key_label) _ word)
    fun x => key_position (q:=q x) (a x) (t x) (z x)

theorem anchorT (h : Fast w fun x => (q x).input) (a : ∀ x, Sound (q x).a.D)
    (t : ∀ x, (q x).a.D.graph.Tree) (k : Ix w z) :
    Fast w fun x => pointCode (Decor.anchor (a x) (z x)) :=
  left (right (right (Rows.pick (Decor.Time.pinsT h)
    (fun x => Decor.key (a x) (z x)) (keyT h a t k))))

theorem endpointT (h : Fast w fun x => (q x).input) (k : Ix w p) (b : Bool) :
    Ix w (fun x => oldFace (q x) (p x) b) ∧
    Fast w (fun x => pointCode (oldPoint (q x) (p x) b)) := by
  have u := right (right (Rows.pick (Decor.Time.pinsT h) p k))
  cases b
  · exact ⟨Decor.Time.dstT h k,right u⟩
  exact ⟨Decor.Time.srcT h k,left u⟩

theorem portT (h : Fast w fun x => (q x).input) (a : ∀ x, Sound (q x).a.D)
    (t : ∀ x, (q x).a.D.graph.Tree) (k : Ix w z) (s : Bits w sense) (l : Qval w L) (j : Bool) :
    ReadPoint w fun x =>
      let i := Decor.main (q x).flip (z x) false
      Stamp.socket ((q x).a.D.corners i) (sense x i) (L x) (Decor.anchor (a x) (z x)) (some j) :=
  socketT (readT h (Decor.Time.donorT h k)) (bitT s (Decor.Time.donorT h k)) l
    (anchorT h a t k) (some j)

end VertexDecision.Universal.Stamp
