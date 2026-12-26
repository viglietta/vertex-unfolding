import VertexDecision.UniversalTileTimeProduction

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
section
variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u} {L : ℚ}

structure Insert (Q : Fin m → Equation (Fin n)) where
  rim : Lattice.Parts Q → List P2
  origin : Lattice.Parts Q → P2

def place (u : ℤ) (o : P2) (x : XY) := o + ((x.1:ℚ) / unit u,(x.2:ℚ) / unit u)

theorem place_eq (u : ℤ) (o : P2) (x : XY) :
    real2 (place u o x) = atCorner (real2 o) (Lattice.unit u)⁻¹ x := by
  ext <;> simp [place,unit,real2,atCorner,realPt,Lattice.unit_eq,pow_succ,div_eq_mul_inv] <;> ring

def edgeRow (s : Insert Q) : Sheet u h Q → List P2 := Sum.elim (fun _ => []) s.rim
def pinRow (s : Insert Q) (x : XY) : Sheet u h Q → P2 :=
  Sum.elim (fun _ => 0) (fun j => place u (s.origin j) x)

variable {a : Sheet u h Q → Bool} (big : 40000 ≤ L) (t : Stations L a) (s : Insert Q)

def Precise := ∀ j e, (s.rim j).map real2 = (t.rest j e).rim ∧
    real2 (s.origin j) = (t.rest j e).origin

theorem edge_eq (ok : Precise t s) (k : Sheet u h Q) (e : Decor.active k = false)
    (j : Lattice.Parts Q) (eq : k = .inr j) :
    (edgeRow s k).map real2 = (face big t k e).rim := by
  subst k
  exact (ok j e).1

theorem pinRow_eq (ok : Precise t s) (k : Sheet u h Q) (e : Decor.active k = false)
    (x : XY) (j : Lattice.Parts Q) (eq : k = .inr j) :
    real2 (pinRow s x k) = atCorner (face big t k e).origin (Lattice.unit u)⁻¹ x := by
  subst k
  exact (place_eq u (s.origin j) x).trans (congrArg (fun o => atCorner o (Lattice.unit u)⁻¹ x) (ok j e).2)

variable (p : PrintOrder (route u h Q).board) (f : Decor.Weld p.data.D → Bool)

def prepare : BaseData (work p f) where
  rim i := edgeRow s (p.rank.symm i)
  main k b := pinRow s (Stamp.oldPoint (work p f) k b) (p.rank.symm (Stamp.oldFace (work p f) k b))
  side _ _ := 0

theorem prepared (ok : Precise t s) : StationMatch big t p f (prepare s p f) :=
  ⟨fun _ e => edge_eq big t s ok _ e,fun _ _ e => pinRow_eq big t s ok _ e _⟩

end

end VertexDecision.Universal.TileTime
