import VertexDecision.UniversalStationTimeTip

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.StationTime
open Flare Trace Trace.Build Tilt TileTime
open VertexDecision.Array (Equation)
open Param (constant negQ)
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A : Type} {w : A → Word} {u : A → ℤ} {p q : A → P2}
  {d e s L : A → ℚ} {i j : A → ℕ}


def step (h : ℚ) (x y : P2) := (1/2:ℚ) • (x+y) - (h/4) • TileTime.spin 1 (y-x)

theorem perp_eq (p : P2) : real2 (TileTime.spin 1 p) = Lock.perp (real2 p) := by
  simp [TileTime.spin,real2,Lock.perp]

theorem step_eq (h : ℚ) (x y : P2) :
    real2 (step h x y) = Lock.Plate.next h (real2 x) (real2 y) := by
  simp [step,realSub,realScale,perp_eq,realAdd,Lock.Plate.next]

theorem stepT (t : Qval w s) (x y : P2) :
    ReadPoint w fun i => step (s i) x y :=
  pointSub (point ((1/2:ℚ) • (x+y))) (scaleT (divQ t (constant 4)) (point (TileTime.spin 1 (y-x))))

def rhombus (h : ℚ) : List P2 :=
  let a := ((1/2,-(1/5)) : P2)
  let b := ((1/2,1/5) : P2)
  let e := ((1,0) : P2)
  [0,step h 0 a,a,step h a e,e,step h e b,b,step h b 0]

theorem rhombus_eq (h : ℚ) :
    (rhombus h).map real2 = 0 :: Lock.Plate.link h := by
  simp only [rhombus,List.map_cons,List.map_nil,step_eq,Lock.Plate.link]
  simp [Lock.Plate.lower,Lock.Plate.upper,Lock.E,real2]
  exact ⟨rfl,rfl⟩

theorem rhombusT (t : Qval w s) :
    Fast w fun i => UniversalRun.outline (rhombus (s i)) := by
  let a := ((1/2,-(1/5)) : P2)
  let b := ((1/2,1/5) : P2)
  let e := ((1,0) : P2)
  exact (point 0).pair ((stepT t 0 a).pair ((point a).pair ((stepT t a e).pair
    ((point e).pair ((stepT t e b).pair ((point b).pair ((stepT t b 0).pair (Fast.const []))))))))

def path (δ : ℚ) (p : P2) :=
  let v : P2 := (δ,-δ)
  blend v (TileTime.spin 1 v) p

def links (δ : ℚ) := (rhombus ((δ/1000)^2)).map (path δ)

theorem path_eq (s : ℚ) (p : P2) :
    real2 (path (s^2) p) = Lock.Plate.path 0 (Ten.Contact.lengthVec s) (real2 p) := by
  simp only [path,blend_eq,perp_eq,Lock.Plate.path,Lock.Plate.footpath,zero_add,sub_zero]
  simp [Ten.Contact.lengthVec,real2]

theorem links_eq (s : ℚ) :
    (links (s^2)).map real2 =
    (Descriptor.link.outlineAt s).map (Lock.Plate.path 0 (Ten.Contact.lengthVec s)) := by
  rw [links,List.map_map]
  simp only [Function.comp_def,path_eq]
  rw [← Function.comp_def (g:=real2),← List.map_map,rhombus_eq]
  simp [Descriptor.outlineAt,Lock.delta]

theorem pathT (t : Qval w s) (b : ReadPoint w p) :
    ReadPoint w fun i => path (s i) (p i) := by
  have r : ReadPoint w fun i => (s i,-s i) := t.pair (negQ t)
  exact blendT r (TileTime.spinT 1 r) b

theorem linksT (t : Qval w s) :
    Fast w fun i => UniversalRun.outline (links (s i)) :=
  mapT (f:=fun i => path (s i)) (rhombusT (sqT (divQ t (constant 1000))))
    (fun j _y v r => pathT (s:=fun i => s (j i)) (t.via j v) r)

end VertexDecision.Universal.StationTime
