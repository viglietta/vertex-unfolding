import VertexDecision.UniversalRegularMatch

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000

open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Distance (Block Rail)
open VertexDecision.Universal.Wire (Sheet Frame route)
variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v : Distance.Block Q} {e : Rail u h Q} {x : XY}
set_option synthInstance.maxSize 16384

open Ten.World
open Decor (main orient anchor aligned Weld)
open Lattice (unit)
variable {L : ℚ}

def fitsAt (sense : Sheet u h Q → Bool) (L : ℚ) (i : Sheet u h Q)
    (T : Fabric.Outline (route u h Q).board u i) :=
  ∀ k, ∀ x, paired i k x → ∀ z : Decor.active k = true,
    ∀ y ∈ Stock.shown L 0 (.inl true),
      embed (((Fabric.connectors h Q).part k z).axes (sense k) x)
        (atCorner T.origin (unit u)⁻¹ x) (Fabric.factor L) y ∈ convexHull ℝ (Lock.Plate.corners T.rim)

theorem mounted (big : 40000 ≤ L) (sense : Sheet u h Q → Bool) (s : simple h v) :
    fitsAt sense L (cell h v) (install h v (mask sense v) (few sense s)
      (by exact_mod_cast big : 40000 ≤ (L:ℝ))) := by
  intro k x g a
  obtain ⟨e,f,eq,rfl,rfl⟩ := pair g
  obtain ⟨i,w⟩ := direction (adjacent e f)
  have r := use_side sense (v:=v) (e:=e) (i:=i) (f:=f) ⟨eq,w⟩
  have c : atCorner (offset (Block.cell v)) (unit u)⁻¹ (Rail.tip e f) = contact i := by
    rw [lines _ _ _ eq,eq]
    exact contact_eq h w
  change ∀ y ∈ Stock.shown L 0 (.inl true),
    embed (((Fabric.connectors h Q).part (edge e) (active e)).axes (sense (edge e)) (Rail.tip e f))
      (atCorner (offset (Block.cell v)) (unit u)⁻¹ (Rail.tip e f)) (Fabric.factor L) y ∈
        convexHull ℝ (outline (1/(10*(L:ℝ))) (mask sense v))
  rw [setting _ _ _ w,c]
  exact full big r

theorem welded {F : Type} {D : Board F} (a : Decor.Sound D) (f : Weld D → Bool)
    (w : Weld D) :
    Wire.contact (main f w true) (main f w false) (anchor a w) ∈ D.pins ∨
    Wire.contact (main f w false) (main f w true) (anchor a w) ∈ D.pins := by
  have k := List.get_mem D.pins (Decor.key a w)
  rw [Decor.at_weld] at k
  cases g : f w
  · right; simpa [main,g,Wire.contact] using k
  left; simpa [main,g,Wire.contact] using k

end VertexDecision.Universal.Regular
