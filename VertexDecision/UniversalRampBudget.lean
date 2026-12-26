import VertexDecision.UniversalRampMeet

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open WallLine Branches Flare Outline DiskSection Cap.Links
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option Elab.async false

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    {c : A.StripCore}
local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Cut" => splitEdge A.sideLabel c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "Peg" => A.strip.pin A.sideLabel c.sel c.order c.p Parameters.tipIndex c.which
local notation "Core" => CoreF U A.WallIndex c.sel

local notation "StartFace" => Branches.initial Wall Cut
local notation "Exit" => (fun (i : Bool) => Peg (Cut,i))
local notation "Print" => (fun (f : Start U → V3 → V2) (i : Start U) => polygon (StartFace i) (f i))
local notation "Base" => (fun (x : R) => outlineFloor c.p (A.point x))
local notation "Marks" => StripSign.Cap.Pins.CoreOrder A c.sel c.p

variable {B t : ℝ} {g C : R → V2} {marks₀ : CoreF U A.WallIndex c.sel → FaceTriple}
    {u : U → V3 → V2} {w : Bool → V3 → V2}
local notation "Plan" => Sum.elim u w

private theorem count (s : A.StripCore) : 3 ≤ Fintype.card (A.FinalFaces s.sel) := by
  let κ : Start U → A.FinalFaces s.sel := fun i => .inl (coreStart (splitEdge A.sideLabel s.sel) i)
  have inj : Function.Injective κ := by
    rintro (x|_|_) (y|_|_) e <;> simp [κ,coreStart,Shell.firstWall,Shell.filler] at e ⊢
    exact e
  have n := Fintype.card_le_of_injective _ inj
  have : Nonempty U := ⟨A.owner A.root⟩
  have p := Fintype.card_pos (α:=U)
  apply le_trans _ n
  simp only [Start,Fintype.card_sum,Fintype.card_bool]
  omega

private theorem twice {x y z : V2} {r : ℝ} (p : sq2 (x-z) ≤ r^2)
    (q : sq2 (y-z) ≤ r^2) : sq2 (x-y) ≤ (2*r)^2 := by
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at p q ⊢
  linarith only [p,q,sq_nonneg (x.1+y.1-2*z.1),sq_nonneg (x.2+y.2-2*z.2)]

omit [Fintype K] in
private theorem base_near {B : ℝ} (q : A.Clean C g)
    (wide : margin A C ≤ B) (x : R) : sq2 (g x-g A.root) ≤ B^2 := by
  have l := horizontal q x
  have j : |(g x).2-(g A.root).2| ≤ A.radius C := by
    apply q.copy.travel Prod.snd _ x
    intro x y
    simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub]
    linarith [sq_nonneg (x.1-y.1)]
  have k := pow_le_pow_left₀ (abs_nonneg _) l 2
  have m := pow_le_pow_left₀ (abs_nonneg _) j 2
  rw [sq_abs] at k m
  have a : 0 ≤ A.radius C := zero_le_one.trans (radius_one A C)
  have n : 2*A.radius C ≤ B := by unfold margin at wide; linarith only [wide,a]
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub]
  linarith only [sq_nonneg (A.radius C),k,m,pow_le_pow_left₀ (by positivity) n 2]

private theorem wall_bound (i : Bool) (a : Gate (StartFace (Sum.inr i)) (Base (rootPin A i)) (Exit i) i (g (rootPin A i)) (g A.root) B (marks₀ (coreStart Cut (Sum.inr i))) (w i)) (x : V3) (p : StartFace (.inr i) x) :
    sq2 (w i x-g (rootPin A i)) ≤ (4*c.L)^2 := by
  rw [← a.atPin,a.rigid _ _ p a.pin]
  cases i
  · exact c.small_core Shell.firstWall _ _ p a.pin
  exact c.small_core (Shell.filler Cut) _ _ p a.pin

private theorem lower_bound (a : Gate (StartFace (Sum.inr true)) (Base (rootPin A true)) (Exit true) true (g (rootPin A true)) (g A.root) B (marks₀ (coreStart Cut (Sum.inr true))) (w true)) : B ≤ 4*c.L := by
  have j := wall_bound true a _ a.endPt
  have out := a.outside
  change B ≤ 1*((w true (Exit true)).1 - (g (rootPin A true)).1) at out
  let y := w true (Exit true)-g (rootPin A true)
  have l : y.1^2 ≤ (4*c.L)^2 := by
    change y.1*y.1 + y.2*y.2 ≤ _ at j
    linarith only [j,sq_nonneg y.2]
  rw [one_mul] at out
  exact out.trans (le_of_sq_le_sq l c.core_pos.le)

theorem ramp_size (q : A.Clean C g) (wide : margin A C ≤ B)
    (plate : ∀ i, StartFace (.inl i) = A.baseFace (outlineFloor c.p) i)
    (coords : ∀ x, u (A.owner x) (Base x) = g x) (sides : ∀ i : Bool, Gate (StartFace (Sum.inr i)) (Base (rootPin A i)) (Exit i) i (g (rootPin A i)) (g A.root) B (marks₀ (coreStart Cut (Sum.inr i))) (w i))
    (b : Bool) (i : Start U) (x : V3) (p : StartFace i x) :
    sq2 (Plan i x - w b (Exit b)) ≤ c.allowance^2 := by
  have bd := wide.trans (lower_bound (sides true))
  have near (i : Start U) (x : V3) (p : StartFace i x) :
      sq2 (Plan i x - g A.root) ≤ (2*(4*c.L))^2 := by
    rcases i with i|j
    · rw [plate] at p
      obtain ⟨z,rfl,rfl⟩ := (base_corner _ _).mp p
      change sq2 (u (A.owner z) (Base z) - g A.root) ≤ _
      rw [coords]
      exact base_near q (bd.trans (by linarith only [c.core_pos])) z
    apply twice (wall_bound j (sides j) _ p)
    rw [← neg_sub,sq2]
    have swap (x : V2) : dot2 (-x) (-x) = sq2 x := by simp [sq2,dot2]
    rw [swap]
    exact base_near q bd _
  have wide' : 2*(2*(4*c.L)) ≤ c.allowance := by
    have n : (4:ℝ) ≤ ((Fintype.card (A.FinalFaces c.sel)+1:ℕ):ℝ) := by
      exact_mod_cast (show 4 ≤ Fintype.card (A.FinalFaces c.sel)+1 by have := count c; omega)
    unfold allowance
    linarith only [mul_le_mul_of_nonneg_right n c.core_pos.le]
  exact (twice (near i x p) (near (.inr b) _ (sides b).endPt)).trans
    (pow_le_pow_left₀ (by have := c.core_pos; linarith only [this]) wide' 2)

end
end VertexDecision.Cap.Pins.StripCore
