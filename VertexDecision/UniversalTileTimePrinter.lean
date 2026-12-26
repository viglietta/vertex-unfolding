import VertexDecision.UniversalTileTimeUpdate

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.TileTime
open Flare Trace Trace.Build Tilt Fabric Distance
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Regular (simple Arrives socket other reaches cell edge)
open Wire (Sheet route)
open Printer
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

variable {A B : Type} {w : A → Word} {v : B → Word} {u : A → ℤ}
  {h : ∀ i, 0 < u i} {n m : A → ℕ} {Q : ∀ i, Fin (m i) → Equation (Fin (n i))}
  {z : ∀ i, Distance.Block (Q i)} {e : ∀ i, Rail (u i) (h i) (Q i)}

open Decor.Time (BaseData)

theorem unrankT {F : A → Type} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    {D : ∀ i, Board (F i)} {p : ∀ i, PrintOrder (D i)}
    (o : Fast w fun i => (p i).output) {k : ∀ i, Fin (p i).data.n} (g : Ix w k) :
    Fast w fun i => (p i).name ((p i).rank.symm (k i)) :=
  Rows.pick (idsT o) k g

theorem mainT {q : A → Decor.Time.Job} {r : ∀ x, BaseData (q x)} {k : ∀ x, Decor.Key (q x).a.D}
    (b : Fast w fun x => (r x).input) (g : Ix w k) (f : Bool) :
    ReadPoint w fun x => (r x).main (k x) f := by
  have t := Decor.Time.pickT (Decor.Time.oldEndsT b) g
  cases f
  · exact right t
  exact left t

variable {a : ∀ i, Sheet (u i) (h i) (Q i) → Bool} {L : A → ℚ}
  {p : ∀ i, PrintOrder (route (u i) (h i) (Q i)).board}
  {f : ∀ i, Decor.Weld (p i).data.D → Bool} {r : ∀ i, BaseData (work (p i) (f i))}

theorem namedT (o : Fast w fun i => (p i).output)
    (names : ∀ i, (p i).name = Printer.name)
    {k : ∀ i, Fin (p i).data.n} (g : Ix w k) :
    Fast w fun i => Printer.name ((p i).rank.symm (k i)) :=
  (unrankT o g).change fun i => congrFun (names i) _

theorem updateT (d : Ready w h Q) (s : Senses w a) (hu : Zval w u) (l : Qval w L)
    (o : Fast w fun i => (p i).output) (names : ∀ i, (p i).name = Printer.name)
    (t : Fast w fun i => (work (p i) (f i)).input) (b : Fast w fun i => (r i).input) :
    Fast w fun i => (update (p i) (f i) (L i) (a i) (r i)).input := by
  have y : Senses w (fun i => sense (a i)) := carried d s
  apply Decor.Time.baseT t (s:=fun i => update (p i) (f i) (L i) (a i) (r i))
  · intro B v j k vj vk
    exact shapeT (a:=fun i => sense (a (j i))) (via d j vj) (carriedVia (a:=fun i => sense (a i)) y j vj) (l.via j vj)
      (namedT (p:=fun i => p (j i)) (o.via j vj) (fun i => names (j i)) vk)
      (Decor.Time.pickT (Rows.via (Decor.Time.rimsT b) j vj) vk)
  · intro B v j k vj vk z
    obtain ⟨x,m⟩ := Stamp.endpointT (q:=fun i => work (p (j i)) (f (j i))) (t.via j vj) vk z
    exact portT (a:=fun i => sense (a (j i))) (via d j vj) (carriedVia (a:=fun i => sense (a i)) y j vj) (hu.via j vj)
      (namedT (p:=fun i => p (j i)) (o.via j vj) (fun i => names (j i)) x) m
      (mainT (r:=fun i => r (j i)) (b.via j vj) vk z)
  intro B v j k vj vk z
  exact Decor.Time.sideT (s:=fun i => r (j i)) (b.via j vj) vk (j:=fun _ => z) (Fast.const [z])

end VertexDecision.Universal.TileTime
