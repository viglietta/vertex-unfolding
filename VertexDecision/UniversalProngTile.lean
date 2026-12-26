import VertexDecision.UniversalProngAll
import VertexDecision.UniversalTileTimePanel

noncomputable section
namespace VertexDecision.Universal.Prong
open Flare Trace.Build Tilt
open Trace hiding pin
open Ten.World (Pose)
open Fabric.Tines (point shape pin outline)
open Lock.Plate (StrictSide)
open scoped Classical
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {T : Pose} {r : ℝ} {L : ℚ} {p q : Pt}

open VertexDecision.Array (Equation)
open VertexDecision.Universal.Distance (Block)
open VertexDecision.Universal.Lattice (unit)
open Fabric.Tines (ray rack)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v : Distance.Block Q}

open Wire (Sheet route)
open Regular (cell)
variable {a : Sheet u h Q → Bool}

structure Outline (L : ℚ) (a : Sheet u h Q → Bool) (i : Sheet u h Q) where
  rim : List V2
  origin : V2
  rich : Lock.Plate.Perimeter rim
  zero : 0 ∈ Lock.Plate.corners rim
  bound : rim.length ≤ 13
  core : ∀ x ∈ (route u h Q).board.corners i,
    atCorner origin (unit u)⁻¹ x ∈ convexHull ℝ (Lock.Plate.corners rim)
  prior : ∀ x, (i,x) ∈ Exclusive.slots (route u h Q).board.pins →
    atCorner origin (unit u)⁻¹ x ∈ Lock.Plate.corners rim
  fit : ∀ k x, Regular.paired i k x → ∀ z : Decor.active k = true,
    ∀ y ∈ Stock.shown L 0 (.inl true),
      embed (((Fabric.connectors h Q).part k z).axes (a k) x)
        (atCorner origin (unit u)⁻¹ x) (Fabric.factor L) y ∈ convexHull ℝ (Lock.Plate.corners rim)

def tile (a : Sheet u h Q → Bool) (big : (40000:ℚ) ≤ L) (v : Distance.Block Q) :
    Outline L a (cell h v) where
  rim := slimList L a v
  origin := Regular.offset (Block.cell v)
  rich := (flexible big a v).rich
  zero := (flexible big a v).zero
  bound := (flexible big a v).bound
  core := (flexible big a v).core
  prior := (flexible big a v).prior
  fit := fun k x g z => ((flexible big a v).passes k x g z).2.2

def station (s : TileTime.Stations L a) (j : Lattice.Parts Q)
    (e : Decor.active (u:=u) (h:=h) (.inr j) = false) : Outline L a (.inr j) where
  rim := (s.rest j e).rim
  origin := (s.rest j e).origin
  rich := (s.rest j e).rich
  zero := (s.rest j e).zero
  bound := (s.rest j e).bound.trans (by decide)
  core := (s.rest j e).core
  prior := (s.rest j e).prior
  fit := s.fit j e

def face (big : 40000 ≤ L) (s : TileTime.Stations L a) (k : Sheet u h Q)
    (e : Decor.active k = false) : Outline L a k := by
  rcases k with ((g|r)|⟨t,_|_⟩|l)|j
  · exact tile a big (.inl g)
  · contradiction
  · contradiction
  · exact tile a big (.inr t)
  · contradiction
  exact station s j e

theorem face_eq (big : 40000 ≤ L) (s : TileTime.Stations L a)
    (v : Distance.Block Q) (e : Decor.active (cell h v) = false) :
    face big s _ e = tile a big v := by cases v <;> rfl

theorem used (big : 40000 ≤ L) (a : Sheet u h Q → Bool) {k : Sheet u h Q}
    {x : XY} (g : Regular.paired (cell h v) k x) (z : Decor.active k = true) :
    let b := Regular.Space.budget (Regular.mask a v)
    let S := tile a big v
    b (atCorner S.origin (unit u)⁻¹ x) = 6/25 ∧
    Ten.Opening.Roof L (embed (((Fabric.connectors h Q).part k z).axes (a k) x)
      (atCorner S.origin (unit u)⁻¹ x) (Fabric.factor L) ⁻¹' Lock.Plate.corners S.rim) :=
  ⟨((flexible big a v).passes k x g z).1,((flexible big a v).passes k x g z).2.1⟩

theorem enter (big : 40000 ≤ L) (a : Sheet u h Q → Bool)
    {x : XY} (hx : (cell h v,x) ∈ Exclusive.slots (route u h Q).board.pins) :
    let b := Regular.Space.budget (Regular.mask a v)
    let S := tile a big v
    ∃ i : Fin 4, PatternFit S.rim 1 1 b (Lens.applyTo (-Regular.axis i)) ∧
      Ahead S.rim (Lens.applyTo (-Regular.axis i)) (atCorner S.origin (unit u)⁻¹ x) := by
  obtain ⟨i,g⟩ := (flexible big a v).enters x hx
  exact ⟨i,(flexible big a v).fit i,g⟩

end VertexDecision.Universal.Prong

