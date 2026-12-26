import VertexDecision.UniversalShearCost
import VertexDecision.UniversalSouthTime

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.Shear
open Flare Cap Cap.Pins Tilt Fabric
open WideTime (Folio actual actual_eq label name source uprightT)
open Printer
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false
attribute [local instance] Wide.closedInhab Wide.closedInhabPlates

def zoom (a : ℚ) (p : P2) : P2 := (a*p.1,a*p.2)

theorem zoom_eq (a : ℚ) (p : P2) : real2 (zoom a p) = (a:ℝ) • real2 p := by
  ext <;> simp [real2,zoom]

theorem zoom_sq (a : ℝ) (x y : V2) :
    sq2 (a • x - a • y) = a^2*sq2 (x-y) := by
  simp [sq2,dot2]
  ring

theorem zoom_turn (a : ℝ) (x y z : V2) :
    Cell.turn (a • x) (a • y) (a • z) = a^2 * Cell.turn x y z := by
  simp [Cell.turn,Plane.det]
  ring

def localPrint (s : Folio) (h : s.req.job.Post → ℚ) (i : s.kit.Flag) : P2 :=
  zoom (h i.1) (actual s i.1 i.2)

theorem localScaled (s : Folio) (h : s.req.job.Post → ℚ)
    (metric : ∀ i, (h i:ℝ)^2 = s.kit.scale i) :
    s.kit.Scaled (real2 ∘ localPrint s h) := by
  intro u x y
  simp only [Function.comp_apply,localPrint,zoom_eq,actual_eq,zoom_sq,metric]

theorem localRows (s : Folio) (h : s.req.job.Post → ℚ) (pos : ∀ i, 0 < h i) :
    s.kit.pins.ConvexRows (real2 ∘ localPrint s h) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ same l r
  change i = j at same
  subst j
  change (⟨i,y⟩ : s.kit.Flag) ≠ ⟨i,(s.kit.ring i).around x⟩ at r
  change 0 < Cell.turn (real2 (localPrint s h ⟨i,x⟩))
    (real2 (localPrint s h ⟨i,(s.kit.ring i).around x⟩)) (real2 (localPrint s h ⟨i,y⟩))
  simp only [localPrint,zoom_eq,actual_eq,zoom_turn]
  have hp : 0 < (h i:ℝ) := by exact_mod_cast pos i
  apply mul_pos (sq_pos_of_pos hp)
  have d := (s.kit.ring i).goes x
  exact ((d.2.2 _ y.property).resolve_left
    (fun e => l (congrArg (Sigma.mk i) (Subtype.ext e)))).resolve_left
      (fun e => r (congrArg (Sigma.mk i) (Subtype.ext e)))

def ratio (L : ℚ) : ℚ := 1/(10*L)

theorem ratio_eq (L : ℚ) : (ratio L : ℝ) = Fabric.factor L := by
  simp [ratio,Fabric.factor]

def amount (x : Word) : (Stamp.job x).Post → ℚ :=
  Sum.elim (fun _ => 1) (fun _ => ratio (Printer.span x))

theorem amount_pos (x : Word) (i) : 0 < amount x i := by
  cases i
  · exact zero_lt_one
  change 0 < ratio (Printer.span x)
  have b : 0 < (Printer.span x) := lt_of_lt_of_le (by norm_num) (Printer.ample x)
  unfold ratio
  positivity

theorem amount_metric (x : Word) (i) :
    (amount x i:ℝ)^2 = (Wide.assembly x).scale i := by
  cases i
  · change ((1:ℚ):ℝ)^2 = 1
    norm_num
  change (ratio (Printer.span x):ℝ)^2 = Fabric.factor (Printer.span x)^2
  rw [ratio_eq]

def plate (x : Word) : (Wide.assembly x).Flag → P2 :=
  localPrint (source true x) (amount x)

def marked (x : Word) := (Wide.assembly x).pins.reprint (Wide.reverseAt x) (plate x)

theorem plate_scaled (x : Word) : (Wide.assembly x).Scaled (real2 ∘ plate x) :=
  localScaled (source true x) (amount x) (amount_metric x)

theorem marked_scaled (x : Word) : (Wide.assembly x).Scaled (real2 ∘ marked x) := by
  intro i p q
  exact ((Wide.assembly x).pins.reprint_sq _ _ (x:=⟨i,p⟩) (y:=⟨i,q⟩) rfl).trans (plate_scaled x i p q)

theorem marked_rows (x : Word) : (Wide.upright x).ConvexRows (real2 ∘ marked x) :=
  (Wide.assembly x).pins.reprint_direct (Wide.reverseAt x) (plate x)
    (localRows (source true x) _ (amount_pos x))

end VertexDecision.Universal.Shear
