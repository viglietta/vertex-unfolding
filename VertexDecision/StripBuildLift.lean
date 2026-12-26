import VertexDecision.StripBuildHeight
import VertexDecision.KeptScale

noncomputable section
namespace VertexDecision.Dilation
open Flare

variable {F V K : Type} {p : V → V3} {uses : F → V → Prop}
    {f g : K → F} {v : K → V}

def Forced (p : V → V3) (uses : F → V → Prop) (f g : K → F) (v : K → V) :=
  ∀ dev : Development (FaceOn p uses), dev.connected →
    ∀ k, dev.place (f k) (p (v k)) = dev.place (g k) (p (v k))

theorem Forced.dilate (h : Forced p uses f g v) {a : ℝ} (ha : 0 < a) :
    Forced (mul a p) uses f g v := by
  have inv := inv_pos.mpr ha
  have same : mul a⁻¹ (mul a p) = p := funext fun _ => inv_smul_smul₀ ha.ne' _
  have t : Forced (mul a⁻¹ (mul a p)) uses f g v := by rwa [same]
  intro d conn k
  exact (carry_eq inv d _ _ _ _).mp (t (carry inv d) conn k)

end VertexDecision.Dilation

namespace VertexDecision.Cap.Pins.StripCore
open Flare Outline DiskSection
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore)

local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "BatchAt" => Batch (UnitDisk A.WallIndex c.sel)
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "Pt" => A.FinalVertices c.sel
local notation "Face" => A.FinalFaces c.sel
local notation "Coord" => install c.sel c.p

def uses (b : BatchAt) :=
  A.strip.shellUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count

def adj (b : BatchAt) :=
  A.strip.shellEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count

def lifted (b : BatchAt) (n : ℕ) (p : Pt → V3) :=
  PolyhedralSphere (FaceOn p (c.uses b)) p (c.uses b) (c.adj b) ∧
  (∀ f, Flags.mass (c.uses b f) ≤ max n 8) ∧
  (∀ i, Flags.mass (c.adj b i) ≤ 28) ∧
  (∀ i : Disk, Flags.mass (c.adj b (.inl (.inr (i,none)))) = 28) ∧
  Dilation.Forced p (c.uses b) (fun k => Shell.plate (A.graph.left k))
    (fun k => Shell.plate (A.graph.right k)) (fun k => .inr (A.point (A.pin (.inl k))))

def fixedTips (b : BatchAt) (height : Disk → ℝ) :=
  b.Valid c.M c.q Wall (rimPos c.sel c.p) c.rank ∧ b.t = height ∧
    ∀ i, ∃ j : Fin 29, b.W i = (b.chart i).candidate c.q (1000*c.M*height i) j

theorem rational_lift
    (privateStart : ∀ k, A.pin k ≠ A.plates.start)
    (n : ℕ) (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ n)
    (height : Disk → ℝ) (positive : ∀ i, 0 < height i)
    (exact : ∀ i, height i ∈ rationals) (large : ∀ i, c.t ≤ height i) :
    ∃ b : BatchAt, c.fixedTips b height ∧ (∀ x, Over rationals (Coord b x)) ∧
      c.lifted b n (Coord b) := by
  obtain ⟨b,h,e,tip,field⟩ := c.ready.given_heights height positive exact
  refine ⟨b,⟨h,e,tip⟩,field,?_⟩
  exact A.strip_lift c.sel c.order c.p privateStart c.ready.core h c.G c.ready.spans
    (c.ready.clear.reindex _) (fun i => by rw [e]; exact (Shell.range_bound c.ready.far _).trans (large i)) n plates

theorem integer_lift
    (privateStart : ∀ k, A.pin k ≠ A.plates.start)
    (n : ℕ) (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ n)
    (height : Disk → ℝ) (positive : ∀ i, 0 < height i)
    (exact : ∀ i, height i ∈ rationals) (large : ∀ i, c.t ≤ height i) :
    ∃ (b : BatchAt) (x : Pt → ETR.Point) (a : ℕ),
      c.fixedTips b height ∧ 0 < a ∧ ETR.spatial ∘ x = Dilation.mul (a:ℝ) (Coord b) ∧
      c.lifted b n (ETR.spatial ∘ x) ∧
      (∀ law, Dilation.realizes (Coord b) (c.uses b) law ↔
        Dilation.realizes (ETR.spatial ∘ x) (c.uses b) law) := by
  obtain ⟨b,tips,field,sphere,side,degree,tip,forced⟩ :=
    c.rational_lift privateStart n plates height positive exact large
  obtain ⟨y,eq⟩ := rational_input _ field
  have hp := Dilation.positive y
  have real : 0 < (Dilation.common y : ℝ) := by exact_mod_cast hp
  refine ⟨b,Dilation.integer y (Dilation.common y),Dilation.common y,tips,hp,?_⟩
  rw [Dilation.cleared,eq]
  exact ⟨rfl,⟨Dilation.sphere real sphere,side,degree,tip,forced.dilate real⟩,
    Dilation.same_law real _ _⟩

end
end VertexDecision.Cap.Pins.StripCore
