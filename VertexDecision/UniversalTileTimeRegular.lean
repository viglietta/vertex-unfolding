import VertexDecision.UniversalTileTimeSource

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

def spin : Fin 4 → P2 → P2
  | 0, p => p
  | 1, p => (-p.2,p.1)
  | 2, p => (-p.1,-p.2)
  | 3, p => (p.2,-p.1)

theorem spin_eq (k : Fin 4) (p : P2) :
    real2 (spin k p) = Regular.spin k (real2 p) := by
  fin_cases k <;> simp [spin,Regular.spin,Regular.turn,real2]

def profile (d : ℚ) : Fin 4 → P2
  | 0 => (-9/40,-7/8 + 117/80*d)
  | 1 => (-3/20,-7/8 + 33/40*d)
  | 2 => (0,-7/8)
  | 3 => (9/40,-7/8 + 99/80*d)

def side (d : ℚ) (b : Bool) (j : Fin 4) : P2 :=
  if b then (-(profile d (3-j)).1,(profile d (3-j)).2) else profile d j

theorem profile_eq (d : ℚ) (j : Fin 4) :
    real2 (profile d j) = Narrow.profile d j := by
  fin_cases j <;> simp [profile,real2,Narrow.profile]

theorem side_eq (d : ℚ) (b : Bool) (j : Fin 4) : real2 (side d b j) = Narrow.side d b j := by
  cases b
  · exact profile_eq d j
  change real2 (-_,_) = (-_,_)
  rw [← profile_eq]
  simp [real2]

def stock (d : ℚ) : Regular.Mode → List P2
  | none => [(0,-7/8)]
  | some b => [side d b 0,side d b 1,side d b 2,side d b 3]

theorem stock_eq (d : ℚ) (m : Regular.Mode) :
    (stock d m).map real2 = Regular.part d m := by
  cases m <;> simp [stock,Regular.part,side_eq]
  simp [real2,Regular.pin]

def sectionRim (d : ℚ) (m : Regular.Mode) (k : Fin 4) :=
  (stock d m).map fun p => spin k p - (0,-7/8)

theorem section_eq (d : ℚ) (m : Regular.Mode) (k : Fin 4) :
    (sectionRim d m k).map real2 = ((Regular.part d m).map (Regular.spin k)).map Regular.move := by
  rw [← stock_eq]
  simp only [sectionRim,List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply,Regular.move,← spin_eq]
  simp [real2,Regular.pin]

def regular (L : ℚ) (m : Regular.Mask) :=
  let d := 1/(10*L)
  sectionRim d (m 0) 0 ++ (sectionRim d (m 1) 1 ++
    (sectionRim d (m 2) 2 ++ sectionRim d (m 3) 3))

theorem regular_eq (L : ℚ) (m : Regular.Mask) :
    (regular L m).map real2 = Regular.rim (1/(10*L)) m := by
  simp only [regular,List.map_append,section_eq,Regular.rim,Regular.stock,Regular.tile]
  simp only [Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat]
  rw [show Regular.spin 0 = id by rfl,List.map_id]
  rfl

end VertexDecision.Universal.TileTime
