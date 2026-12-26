import VertexDecision.UniversalStationTimeBase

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

def frac (t : ℚ) : Fin 7 → ℚ
  | 0 => 0
  | 1 => t
  | 2 => 1/3
  | 3 => 1/2
  | 4 => 2/3
  | 5 => 1-t
  | 6 => 1

def bend (h : ℚ) (a b : P2) (t : ℚ) : P2 :=
  (a.1+t*(b.1-a.1)+h*t*(1-t)*(b.2-a.2),
   a.2+t*(b.2-a.2)-h*t*(1-t)*(b.1-a.1))

theorem frac_eq (t : ℚ) (k : Fin 7) : (frac t k : ℝ) = Ten.End.frac t k := by
  fin_cases k <;> simp [frac,Ten.End.frac]

theorem bend_eq (h : ℚ) (a b : P2) (t : ℚ) :
    real2 (bend h a b t) = Ten.End.bend h (real2 a) (real2 b) t := by
  simp [bend,Ten.End.bend,real2]

theorem fracT (a : Qval w s) (k : Fin 7) : Qval w fun i => frac (s i) k := by
  fin_cases k
  · exact constant 0
  · exact a
  · exact constant (1/3)
  · exact constant (1/2)
  · exact constant (2/3)
  · exact subQ (constant 1) a
  exact constant 1

theorem bendT (h : Qval w d) (a : ReadPoint w p) (b : ReadPoint w q) (t : Qval w s) :
    ReadPoint w fun i => bend (d i) (p i) (q i) (s i) := by
  have k := mulQ (mulQ h t) (subQ (constant 1) t)
  have x := subQ (left b) (left a)
  have y := subQ (right b) (right a)
  exact (addQ (addQ (left a) (mulQ t x)) (mulQ k y)).pair
    (subQ (addQ (right a) (mulQ t y)) (mulQ k x))

variable {n m : ℕ} [NeZero n]

def shape (d δ : ℚ) (f : Fin n → P2) (r : Fin m → Ten.End.Index n) (i : Fin m) :=
  bend ((δ/1000)^2*d) (f (r i).1) (f ((r i).1+1)) (frac (δ/1000) (r i).2)

theorem shape_eq (d δ : ℚ) {f : Fin n → P2} {g : Fin n → V2} (a : ∀ i, real2 (f i) = g i)
    (r : Fin m → Ten.End.Index n) (i : Fin m) :
    real2 (shape d δ f r i) = Ten.End.shape d δ g r i := by
  simp [shape,bend_eq,a,frac_eq,Ten.End.shape,Ten.End.expand,Ten.End.H,Ten.End.τ]

theorem shapeT (a : Qval w d) (b : Qval w e) {f : A → Fin n → P2}
    (c : ∀ j, ReadPoint w fun i => f i j) (r : Fin m → Ten.End.Index n) (k : Fin m) :
    ReadPoint w fun i => shape (d i) (e i) (f i) r k := by
  have t := divQ b (constant 1000)
  exact bendT (mulQ (sqT t) a) (c _) (c _) (fracT t _)

end VertexDecision.Universal.StationTime
