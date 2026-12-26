import VertexDecision.UniversalCompactHull
import VertexDecision.UniversalCompactSpace
import VertexDecision.UniversalCompactSenseLength
import VertexDecision.UniversalProngFlexible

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
open VertexDecision.Universal.Distance (Rail Box)

def slimList (L : ℚ) (sense : Sheet u h Q → Bool) (v : Distance.Block Q) :=
  Compact.rim (1/(10*(L:ℝ))) (Regular.mask sense v)

theorem slim_socket (big : 40000 ≤ L) (sense : Sheet u h Q → Bool)
    {k : Sheet u h Q} {x : XY} (g : Regular.paired (Regular.cell h v) k x)
    (a : Decor.active k = true) :
    Regular.Space.budget (Regular.mask sense v) (mark u v x) = 6/25 ∧
    Ten.Opening.Roof L (profile L sense v k a x ⁻¹' Lock.Plate.corners (slimList L sense v)) ∧
    ∀ y ∈ Stock.shown L 0 (.inl true),
      profile L sense v k a x y ∈ convexHull ℝ (Lock.Plate.corners (slimList L sense v)) := by
  obtain ⟨e,f,eq,rfl,rfl⟩ := Regular.pair g
  obtain ⟨i,w⟩ := Regular.direction (Regular.adjacent e f)
  have ok := Regular.use_side sense (v:=v) (e:=e) (i:=i) (f:=f) ⟨eq,w⟩
  have c : mark u v (Rail.tip e f) = Regular.contact i := by
    unfold mark
    rw [Regular.lines _ _ _ eq,eq]
    exact Regular.contact_eq h w
  unfold profile
  rw [Regular.setting _ _ _ w,c]
  exact ⟨Regular.Space.pin_limit ok,Compact.clear (by exact_mod_cast big) ok,fun z hz =>
    Compact.expanded (Regular.small (by exact_mod_cast big : (40000:ℝ) ≤ L)) _
      (Regular.full big ok z hz)⟩

structure Flexible (L : ℚ) (sense : Sheet u h Q → Bool) (v : Distance.Block Q) : Prop where
  bound : (slimList L sense v).length ≤ 13
  rich : Lock.Plate.Perimeter (slimList L sense v)
  zero : 0 ∈ Lock.Plate.corners (slimList L sense v)
  core : ∀ x ∈ (route u h Q).board.corners (Regular.cell h v),
    mark u v x ∈ convexHull ℝ (Lock.Plate.corners (slimList L sense v))
  prior : ∀ x, (Regular.cell h v,x) ∈ Exclusive.slots (route u h Q).board.pins →
    mark u v x ∈ Lock.Plate.corners (slimList L sense v)
  size : Box (Trace.center (Block.cell v)) (7/8)
    ((fun z => z-offset (Block.cell v)) '' Lock.Plate.corners (slimList L sense v))
  own : ∀ z, Regular.Space.budget (Regular.mask sense v) z ≤ 1
  fit : ∀ i, PatternFit (slimList L sense v) 1 1 (Regular.Space.budget (Regular.mask sense v))
    (Lens.applyTo (-Regular.axis i))
  enters : ∀ x, (Regular.cell h v,x) ∈ Exclusive.slots (route u h Q).board.pins →
    ∃ i, Ahead (slimList L sense v) (Lens.applyTo (-Regular.axis i)) (mark u v x)
  passes : ∀ k x, Regular.paired (Regular.cell h v) k x → ∀ a : Decor.active k = true,
    Regular.Space.budget (Regular.mask sense v) (mark u v x) = 6/25 ∧
    Ten.Opening.Roof L (profile L sense v k a x ⁻¹' Lock.Plate.corners (slimList L sense v)) ∧
    ∀ y ∈ Stock.shown L 0 (.inl true),
      profile L sense v k a x y ∈ convexHull ℝ (Lock.Plate.corners (slimList L sense v))

theorem flexible (big : 40000 ≤ L) (sense : Sheet u h Q → Bool) (v : Distance.Block Q) :
    Flexible L sense v := by
  have b : (40000:ℝ) ≤ L := by exact_mod_cast big
  have d : ScalarQ (1/(10*(L:ℝ))) := .div .one ((numQ 10).mul ⟨L,rfl⟩)
  refine ⟨Compact.thirteen _ _ _,Compact.perim (Regular.small b) _,?_,?_,?_,
    Compact.normal b _ _,fun z => (Regular.Space.reserve _ z).2,
    Compact.prototype (Regular.small b) d _,?_,fun _ _ g => slim_socket big sense g⟩
  · have e := Compact.pin_at (1/(10*(L:ℝ))) (Regular.mask sense v) 0
    simpa [slimList,Regular.contact,Regular.spin,Regular.move] using e
  · exact fun _ g => Compact.expanded (Regular.small b) _ (Regular.core h (Regular.controls _ g))
  · intro x hx
    obtain ⟨q,g,rfl⟩ := Regular.prior v hx
    obtain ⟨i,w⟩ := Regular.direction g
    unfold mark
    rw [Regular.contact_eq h w]
    exact Compact.pin_at _ _ _
  intro x hx
  obtain ⟨q,g,rfl⟩ := Regular.prior v hx
  obtain ⟨i,w⟩ := Regular.direction g
  refine ⟨i,?_⟩
  unfold mark
  rw [Regular.contact_eq h w]
  exact fun _ hz ne => Compact.ahead (Regular.small b) d _ i hz ne

end VertexDecision.Universal.Prong

