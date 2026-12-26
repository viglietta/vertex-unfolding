import VertexDecision.DiskBranchSize

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Flare Outline DiskSection DiskStrict Branches Cap.Links
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 370000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    {c : A.StripCore}

local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Face" => A.FinalFaces c.sel

local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "N" => (Fintype.card Face+1)

def allowance (c : A.StripCore) : ℝ := 1+((Fintype.card (A.FinalFaces c.sel)+1:ℕ):ℝ)*(4*c.L)

private theorem core_size {U E D : Type} {u : Fintype U} {e : Fintype E}
    {M δ : ℝ} {walls : Shell.Core U E → V3 → Prop} {rim : D → Fin 3 → V3} {s : E}
    (a : @Shell.Clear U E D u e M δ walls rim s) :
    0 < δ ∧ (∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ δ^2) :=
  ⟨a.positive,a.small⟩

private theorem scalar (n : ℕ) {l : ℝ} (p : 0 < l) :
    1 ≤ 1+((n+1:ℕ):ℝ)*l ∧ l ≤ 1+((n+1:ℕ):ℝ)*l := by
  have a : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by simp
  constructor <;> linarith only [mul_le_mul_of_nonneg_right a p.le,p]

private theorem margin {M δ B t : ℝ} (p : 10000 ≤ M) (q : 0 < δ) (e : δ ≤ B) (r : 4*M*B ≤ t) :
    2*M*δ ≤ t := by
  have m : 0 < M := by linarith
  linarith only [r,mul_pos m q,mul_le_mul_of_nonneg_left e m.le]

theorem allowance_bounds (c : A.StripCore) :
    1 ≤ c.allowance ∧ 4*c.L ≤ c.allowance := by
  have a : 0 < 4*c.L := (core_size c.ready.clear).1
  exact scalar (Fintype.card (A.FinalFaces c.sel)) a

theorem Scheduled.room {b : Batch (UnitDisk A.WallIndex c.sel)} (h : c.Scheduled c.allowance b) (i : Disk) :
    2*c.M*(4*c.L) ≤ b.t i :=
  margin (δ:=4*c.L) (M:=c.M) (B:=c.allowance) c.ready.space.big (core_size c.ready.clear).1 (allowance_bounds c).2 (h.scale i)

theorem Scheduled.fit {b : Batch (UnitDisk A.WallIndex c.sel)} {F : Type} [Fintype F] {f : F → V3 → Prop}
    (h : c.Scheduled c.allowance b)
    {o : Index} {z : V2} {d : Disk} {s : Walk b c.M d o z}
    {x : Index → V2} {i : Index} {k : Child c.M (x i)}
    {E : Type} [Fintype E] (m : Dock Disk E)
    (desc : m.Descending c.M c.allowance N b.t)
    {u v : End E} (out : m.away u) (step : m.G.exit u v)
    (parent : d = m.G.port u) (child : k.t = b.t (m.G.port (opp v)))
    (placed : PlacedBranch b Wall k.whole (x i) k.t N f)
    (free : i ≠ o) (one : DiskMap.orig i = DiskMap.orig (next i)) :
    Graft s x i k := by
  have dp : 0 < 4*c.L := (core_size c.ready.clear).1
  have budget : ((N:ℕ):ℝ)*(4*c.L) ≤ c.allowance := le_add_of_nonneg_left (show (0:ℝ) ≤ 1 from zero_le_one)
  have size := placed.size h.1.1 c.ready.core.frame dp (core_size c.ready.clear).2 h.room
    h.1.2.2 k.positive budget
  exact graft_from_heights m desc c.ready.space.big (allowance_bounds c).1 out step
    parent child size free one

end
end VertexDecision.Cap.Pins.StripCore
