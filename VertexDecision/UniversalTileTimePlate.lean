import VertexDecision.UniversalTileTimeFork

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

abbrev Tool := Regular.Mask ⊕ Fin 4

def plate (L : ℚ) : Tool → List P2 := Sum.elim (regular L) (fork L)
def pivot : Tool → P2 := Sum.elim (fun _ => (0,7/8)) (fun k => spin k (0,7/8))

def unit (u : ℤ) := 20000000000000000000 * (((u : ℚ)*u)*((u : ℚ)*u))

def pin (u : ℤ) (p : Pt) (c : Tool) (x : XY) : P2 :=
  pivot c - (2*(p.1:ℚ),2*(p.2:ℚ)) + (x.1/unit u,x.2/unit u)

theorem pin_eq (u : ℤ) (p : Pt) (c : Tool) (x : XY) :
    real2 (pin u p c x) =
      atCorner (real2 (pivot c) - Trace.center p) (Lattice.unit u)⁻¹ x := by
  ext <;> simp [pin,unit,real2,atCorner,Trace.center,realPt,Lattice.unit_eq,pow_succ,div_eq_mul_inv] <;> ring

theorem pivot_eq (k : Fin 4) :
    real2 (pivot (.inr k)) = Tines.level (Regular.pose k false) := by
  fin_cases k <;> ext <;>
    simp [pivot,spin,real2,Tines.level,Regular.pose,Regular.axis,Regular.spin,Regular.turn]

section
variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u} {L : ℚ}

def tool (a : Sheet u h Q → Bool) (z : Distance.Block Q) : Tool :=
  if simple h z then .inl (Regular.mask a z) else .inr (stem (present h z))

theorem plate_eq (a : Sheet u h Q → Bool) (big : 40000 ≤ L) (z : Distance.Block Q) :
    (plate L (tool a z)).map real2 = (tile a big z).rim := by
  rw [tool,tile]
  by_cases k : simple h z
  · rw [ite_eq_left k,dite_eq_left k]
    exact regular_eq _ _
  rw [ite_eq_right k,dite_eq_right k]
  change (fork L (stem (present h z))).map real2 = Tines.outline (Bough.pose h z) L
  rw [pose k,fork_eq]

theorem post_eq (a : Sheet u h Q → Bool) (big : 40000 ≤ L) (z : Distance.Block Q) (x : XY) :
    real2 (pin u (Block.cell z) (tool a z) x) =
      atCorner (tile a big z).origin (Lattice.unit u)⁻¹ x := by
  rw [pin_eq,tool,tile]
  by_cases k : simple h z
  · rw [ite_eq_left k,dite_eq_left k]
    change atCorner (real2 (pivot (.inl (Regular.mask a z))) - Trace.center (Block.cell z)) _ _ =
      atCorner (Regular.offset (Block.cell z)) _ _
    norm_num [Regular.offset,Regular.pin,pivot,real2]
  rw [ite_eq_right k,dite_eq_right k,pivot_eq]
  change atCorner _ _ _ = atCorner (Tines.shift (Bough.pose h z) (Block.cell z)) _ _
  rw [pose k]
  rfl

end

end VertexDecision.Universal.TileTime
