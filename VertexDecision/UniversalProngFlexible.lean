import VertexDecision.UniversalProngWire
import VertexDecision.UniversalSweepGrid
import VertexDecision.UniversalAwningSquare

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
open Regular (axis offset contact)
open VertexDecision.Universal.Distance (Rail)
variable {sense : Sheet u h Q → Bool}

theorem unused (sense : Sheet u h Q → Bool) (v : Distance.Block Q) :
    ∃ i : Fin 4, Regular.mask sense v i = none := by
  obtain ⟨q,e,k⟩ := Bough.gap h v
  obtain ⟨i,c⟩ := Regular.direction e
  refine ⟨i,?_⟩
  have z : ¬ Regular.reaches h v i := by
    rintro ⟨⟨a,f⟩,eq,x⟩
    change Block.cell v = Regular.socket a f at eq
    change realPt (Regular.other a f - Regular.socket a f) = Regular.axis i at x
    rw [← eq,← c] at x
    have y : Regular.other a f - Block.cell v = q - Block.cell v :=
      Prod.ext (Int.cast_injective (α:=ℝ) (congrArg Prod.fst x))
        (Int.cast_injective (α:=ℝ) (congrArg Prod.snd x))
    exact k ((sub_left_inj.mp y) ▸ (Bough.used (e:=a) (f:=f) eq).2)
  rw [Regular.mask,dite_eq_right z]

theorem thirteen (r : ℝ) (sense : Sheet u h Q → Bool) (v : Distance.Block Q) :
    (Regular.rim r (Regular.mask sense v)).length ≤ 13 := by
  obtain ⟨i,e⟩ := unused sense v
  rw [Regular.rim,List.length_map,Regular.stock,Regular.sides]
  generalize Regular.mask sense v = M at *
  have c (j : Fin 4) : (M j).isSome.toNat ≤ 1 := by cases (M j).isSome <;> decide
  have t : (M i).isSome.toNat = 0 := by rw [e]; rfl
  have a := c 0
  have b := c 1
  have d := c 2
  have f := c 3
  have w : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases w with rfl | rfl | rfl | rfl <;> omega

def list (L : ℚ) (sense : Sheet u h Q → Bool) (v : Distance.Block Q) :=
  Regular.rim (1/(10*(L:ℝ))) (Regular.mask sense v)

def mark (u : ℤ) (v : Distance.Block Q) (x : XY) :=
  atCorner (offset (Block.cell v)) (unit u)⁻¹ x

def profile (L : ℚ) (sense : Sheet u h Q → Bool) (v : Distance.Block Q) (k : Sheet u h Q)
    (a : Decor.active k = true) (x : XY) :=
  embed (((Fabric.connectors h Q).part k a).axes (sense k) x) (mark u v x) (Fabric.factor L)

theorem match_socket (big : 40000 ≤ L) (sense : Sheet u h Q → Bool)
    {k : Sheet u h Q} {x : XY} (g : Regular.paired (Regular.cell h v) k x)
    (a : Decor.active k = true) :
    Regular.Space.budget (Regular.mask sense v) (mark u v x) = 6/25 ∧
    Ten.Opening.Roof L (profile L sense v k a x ⁻¹' Lock.Plate.corners (list L sense v)) ∧
    ∀ y ∈ Stock.shown L 0 (.inl true),
      profile L sense v k a x y ∈ convexHull ℝ (Lock.Plate.corners (list L sense v)) := by
  obtain ⟨e,f,eq,rfl,rfl⟩ := Regular.pair g
  obtain ⟨i,w⟩ := Regular.direction (Regular.adjacent e f)
  have ok := Regular.use_side sense (v:=v) (e:=e) (i:=i) (f:=f) ⟨eq,w⟩
  have c : mark u v (Rail.tip e f) = Regular.contact i := by
    unfold mark
    rw [Regular.lines _ _ _ eq,eq]
    exact Regular.contact_eq h w
  unfold profile
  rw [Regular.setting _ _ _ w,c]
  exact ⟨Regular.Space.pin_limit ok,Regular.clear (by exact_mod_cast big) ok,Regular.full big ok⟩

end VertexDecision.Universal.Prong

