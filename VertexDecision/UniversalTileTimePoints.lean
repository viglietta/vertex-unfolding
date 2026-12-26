import VertexDecision.UniversalTileTimeData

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

def coords (x : Pt) := pairWords (ratWord x.1) (ratWord x.2)

theorem coordT {x : A → Pt} (a : Point w x) : Fast w fun i => coords (x i) :=
  a.fst.pair a.snd

theorem readT {x : A → Pt} (a : Fast w fun i => coords (x i)) : Point w x :=
  ⟨left a,right a⟩

theorem centerT (a : Fast w fun i => blockName (z i)) : Point w fun i => Block.cell (z i) := by
  apply readT
  apply bySum (i:=z) (c:=fun _ => gridCode) (d:=fun _ => siteCode)
    (f:=fun _ r => coords (Block.cell r)) a
  · exact fun _ _ _ b => coordT (gridT b)
  exact fun _ _ _ b => coordT (locT b)

theorem endsT (d : Ready w h Q) (a : Fast w fun i => railName (e i)) :
    Point w (fun i => Rail.start (e i)) ∧ Point w (fun i => Rail.stop (e i)) := by
  suffices k : Fast w (fun i => pairWords (coords (Rail.start (e i))) (coords (Rail.stop (e i)))) from
    ⟨readT (left k),readT (right k)⟩
  apply bySum (i:=e) (c:=fun _ => latticeCode) (d:=fun _ => sum siteCode leadName)
    (f:=fun _ r => pairWords (coords (Rail.start r)) (coords (Rail.stop r))) a
  · intro B v j y b p
    obtain ⟨f,g,_⟩ := latticeRead (d.size.via j b) p
    exact (coordT (gridT f)).pair (coordT (gridT g))
  intro B v j y _ b
  apply bySum (i:=y) (c:=fun _ => siteCode) (d:=fun _ => leadName)
    (f:=fun _ r => pairWords (coords (Outlet.start r)) (coords (Outlet.stop r))) b
  · exact fun _ _ _ p => (coordT (fromT p)).pair (coordT (locT p))
  exact fun _ _ _ p => (coordT (locT (mouthT p))).pair (coordT (endT p))

def unitVec : Fin 4 → Pt
  | 0 => (0,-1)
  | 1 => (1,0)
  | 2 => (0,1)
  | _ => (-1,0)

theorem vector (x : Pt) (k : Fin 4) : x = unitVec k ↔ realPt x = Regular.axis k := by
  have g : realPt (unitVec k) = Regular.axis k := by
    fin_cases k <;> ext <;> simp [realPt,unitVec,Regular.axis,Regular.spin,Regular.turn]
  rw [← g]
  simp [realPt,Prod.ext_iff]

theorem arrivesT (d : Ready w h Q) (a : Fast w fun i => blockName (z i))
    (b : Fast w fun i => railName (e i)) {f : A → Bool} {k : A → Fin 4}
    (t : Small w f) (y : Small w k) :
    Bit w fun i => decide (Arrives (z i) (k i) (e i) (f i)) := by
  obtain ⟨l,r⟩ := endsT d b
  have p := centerT a
  have u := Point.table (y.map unitVec)
  apply t (fun j i => [decide (Arrives (z i) (k i) (e i) j)])
  intro j
  cases j
  · exact (band (pointEq p l) (pointEq (r.sub l) u)).change fun i => by
      simp [Arrives,Regular.socket,other,vector]
  exact (band (pointEq p r) (pointEq (l.sub r) u)).change fun i => by
    simp [Arrives,Regular.socket,other,vector]

end VertexDecision.Universal.TileTime
