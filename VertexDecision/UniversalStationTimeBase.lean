import VertexDecision.UniversalTileTimeCenter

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

def rate (u : ℤ) : ℚ := 1 / u
def delta (u : ℤ) : ℚ := (rate u)^2

theorem rate_eq (u : ℤ) : (rate u : ℝ) = Lattice.rate u := by simp [rate,Lattice.rate]
theorem delta_eq (u : ℤ) : (delta u : ℝ) = Lattice.rate u ^ 2 := by simp [delta,rate_eq]

theorem sqT (t : Qval w s) : Qval w (fun x => s x ^ 2) :=
  (mulQ t t).change fun x => by simp only [sq]

theorem rateT (t : Zval w u) : Qval w fun x => rate (u x) := divQ (constant 1) t
theorem deltaT (t : Zval w u) : Qval w fun x => delta (u x) := sqT (rateT t)

theorem point (x : P2) : ReadPoint w fun _ => x := Fast.const _

theorem scaleT (f : Qval w s) (x : ReadPoint w p) :
    ReadPoint w fun i => s i • p i :=
  (mulQ f (left x)).pair (mulQ f (right x))

theorem realScale (f : ℚ) (x : P2) :
    real2 (f • x) = (f : ℝ) • real2 x := by ext <;> simp [real2]

def blend (a b z : P2) : P2 := z.1 • a + z.2 • b

theorem blend_eq (a b z : P2) : real2 (blend a b z) = Lock.place (real2 a) (real2 b) (real2 z) := by
  ext <;> simp [real2,blend,Lock.place]

theorem blendT {r : A → P2} (a : ReadPoint w p) (b : ReadPoint w q) (z : ReadPoint w r) :
    ReadPoint w fun i => blend (p i) (q i) (r i) :=
  pointAdd (scaleT (left z) a) (scaleT (right z) b)

def ringAt {m : ℕ} (f : Fin m → P2) := (List.finRange m).map f

theorem ringAt_eq {m : ℕ} {f : Fin m → P2} {g : Fin m → V2}
    (k : ∀ i, real2 (f i) = g i) :
    (ringAt f).map real2 = PhysicalHinge.cycle g := by
  simp only [ringAt,List.map_map,Function.comp_def,k,PhysicalHinge.cycle]

theorem ringAtT {m : ℕ} {f : A → Fin m → P2}
    (t : ∀ i, ReadPoint w fun x => f x i) :
    Fast w fun x => UniversalRun.outline (ringAt (f x)) := fixedT _ f t

theorem mapT {l : A → List P2} {f : A → P2 → P2}
    (a : Fast w fun i => UniversalRun.outline (l i))
    (b : ∀ {B : Type} {v : B → Word} (j : B → A) (y : B → P2),
      Fast v (fun i => w (j i)) → ReadPoint v y → ReadPoint v (fun i => f (j i) (y i))) :
    Fast w (fun i => UniversalRun.outline ((l i).map (f i))) :=
  Rows.map (l:=l) (c:=fun _ => xy) (f:=f) (d:=fun _ => xy) a b

end VertexDecision.Universal.StationTime
