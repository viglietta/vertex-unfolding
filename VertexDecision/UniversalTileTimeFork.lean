import VertexDecision.UniversalTileTimeRegular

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

def U (d : ℚ) := (559/80*d)/(1+17/20*d)
def V (d : ℚ) := (559/80*d-17/20*d*(77/16*d))/(1-187/400*(d*d))
def Z (d : ℚ) := 77/16*d-11/20*d*V d

def vertex (d : ℚ) : Fin 10 → P2
  | 0 => (-35/4+U d,U d)
  | 1 => (-3/2,33/40*d)
  | 2 => (0,0)
  | 3 => (35/4-V d,Z d)
  | 4 => (35/4-33/40*d,29/4)
  | 5 => (35/4,35/4)
  | 6 => (35/4-99/80*d,11)
  | 7 => (-35/4+99/80*d,11)
  | 8 => (-35/4,35/4)
  | 9 => (-35/4+33/40*d,29/4)

theorem parameters (d : ℚ) : (U d : ℝ) = Ten.Fork.U d ∧
    (V d : ℝ) = Ten.Fork.V d ∧ (Z d : ℝ) = Ten.Fork.Z d := by
  simp [U,V,Z,Ten.Fork.U,Ten.Fork.V,Ten.Fork.Z,sq]

theorem vertex_eq (L : ℚ) (i : Fin 10) : real2 (vertex (1/L) i) = Ten.Fork.tile L i := by
  obtain ⟨u,v,z⟩ := parameters (L⁻¹)
  fin_cases i <;> simp [vertex,real2,Ten.Fork.tile,Ten.Fork.vertex,u,v,z]

def tine (L : ℚ) (k : Fin 4) (i : Fin 10) := spin k ((1/10:ℚ) • vertex (1/L) i)

theorem plane (p : P2) (k : Fin 4) :
    real2 (spin k ((1/10:ℚ) • p)) = embed (Regular.pose k false) 0 (1/10) (real2 p) := by
  fin_cases k <;> ext <;>
    simp [real2,spin,Regular.pose,Regular.spin,Regular.axis,Regular.turn,embed,Lock.place,hand]

theorem tine_eq (L : ℚ) (k : Fin 4) (i : Fin 10) :
    real2 (tine L k i) = Tines.point (Regular.pose k false) L i := by
  rw [tine,plane,vertex_eq]
  rfl

def fork (L : ℚ) (k : Fin 4) := (List.finRange 10).map (tine L k)

theorem fork_eq (L : ℚ) (k : Fin 4) :
    (fork L k).map real2 = Tines.outline (Regular.pose k false) L := by
  have a : 0 < Lock.det (Regular.pose k false).u (Regular.pose k false).v := by
    fin_cases k <;> norm_num [Regular.pose,Regular.axis,Regular.spin,Regular.turn,hand,Lock.det]
  simp only [fork,List.map_map,Function.comp_def,tine_eq,Tines.outline,ite_eq_left a]

end VertexDecision.Universal.TileTime
