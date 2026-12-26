import VertexDecision.UniversalTileTimeInsert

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

open Param (constant)
variable {s : ∀ i, Insert (Q i)} {k : ∀ i, Sheet (u i) (h i) (Q i)} {x : A → XY}

def Incoming (w : A → Word) {n m : A → ℕ} {Q : ∀ i, Fin (m i) → Equation (Fin (n i))}
    (s : ∀ i, Insert (Q i)) : Prop :=
  ∀ {B : Type} {v : B → Word} (j : B → A) (p : ∀ i, Lattice.Parts (Q (j i))),
    Fast v (fun i => w (j i)) → Fast v (fun i => partName (p i)) →
    Fast v (fun i => UniversalRun.outline ((s (j i)).rim (p i))) ∧
    ReadPoint v (fun i => (s (j i)).origin (p i))

theorem incomingVia (g : Incoming w s) (j : B → A) (f : Fast v fun i => w (j i)) :
    Incoming v fun i => s (j i) := by
  intro C c l p t y
  exact g (fun i => j (l i)) p (f.via l t) y

theorem placeT (hu : Zval w u) {o : A → P2} (b : ReadPoint w o) (r : Point w x) :
    ReadPoint w fun i => place (u i) (o i) (x i) := by
  have k := mulQ hu hu
  have f := mulQ (constant 20000000000000000000) (mulQ k k)
  exact (addQ (left b) (divQ r.fst f)).pair (addQ (right b) (divQ r.snd f))

theorem edgeRowT (g : Incoming w s) (b : Fast w fun i => Printer.name (k i)) :
    Fast w fun i => UniversalRun.outline (edgeRow (s i) (k i)) := by
  apply bySum (i:=k) (c:=fun _ => frameName) (d:=fun _ => partName)
    (f:=fun i r => UniversalRun.outline (edgeRow (s i) r)) b
  · exact fun _ _ _ _ => Fast.const []
  exact fun j p t e => (g j p t e).1

theorem pinRowT (g : Incoming w s) (hu : Zval w u) (b : Fast w fun i => Printer.name (k i))
    (r : Fast w fun i => pointCode (x i)) : ReadPoint w fun i => pinRow (s i) (x i) (k i) := by
  apply bySum (i:=k) (c:=fun _ => frameName) (d:=fun _ => partName)
    (f:=fun i y => xy (pinRow (s i) (x i) y)) b
  · exact fun _ _ _ _ => Fast.const (xy 0)
  exact fun j p t e => placeT (hu.via j t) (g j p t e).2 ((Stamp.decode r).via j t)

variable {p : ∀ i, PrintOrder (route (u i) (h i) (Q i)).board}
  {f : ∀ i, Decor.Weld (p i).data.D → Bool}

theorem prepareT (g : Incoming w s) (hu : Zval w u)
    (o : Fast w fun i => (p i).output) (names : ∀ i, (p i).name = Printer.name)
    (t : Fast w fun i => (work (p i) (f i)).input) :
    Fast w fun i => (prepare (s i) (p i) (f i)).input := by
  apply Decor.Time.baseT t (s:=fun i => prepare (s i) (p i) (f i))
  · intro B v j k vj vk
    exact edgeRowT (s:=fun i => s (j i)) (incomingVia g j vj)
      (namedT (p:=fun i => p (j i)) (o.via j vj) (fun i => names (j i)) vk)
  · intro B v j k vj vk z
    obtain ⟨x,m⟩ := Stamp.endpointT (q:=fun i => work (p (j i)) (f (j i))) (t.via j vj) vk z
    exact pinRowT (s:=fun i => s (j i)) (incomingVia g j vj) (hu.via j vj)
      (namedT (p:=fun i => p (j i)) (o.via j vj) (fun i => names (j i)) x) m
  exact fun _ _ _ _ _ => Fast.const (xy 0)

end VertexDecision.Universal.TileTime
