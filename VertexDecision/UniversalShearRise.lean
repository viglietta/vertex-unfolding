import VertexDecision.UniversalShearRiseLayer

noncomputable section
namespace VertexDecision.Universal.Shear
open Cap Cap.Pins Tilt Flare Filter _root_.Topology
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false


variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    {A : Pins U K R} {task : Prop} {n b : ℕ} {C M : R → P2} {F : U → P2} {w : U → ℝ}

theorem margin_bits (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b) :
    radiusBits n (Fintype.card R) (Fintype.card U) + 5 ≤ baseBits n b := by
  have a : radiusBits n (Fintype.card R) (Fintype.card U) ≤ radiusBits n (45*b) (4*b) := by
    unfold radiusBits
    gcongr <;> omega
  unfold baseBits
  omega

theorem precision_ok (n b : ℕ) :
    4 * baseBits n b + 5 ≤ precision (fixedBits n b) b := by
  unfold precision stageBits fixedBits
  omega

theorem fit_scale {n m d : ℕ} {B : ℚ} {x y : ℝ} (c : SmallRat m (B:ℝ)) (size : m+5 ≤ n)
    (bnd : ((2:ℝ)^(2*n+2))⁻¹ < x-y ∧ x < (2:ℝ)^(n+1)) :
    4*((Dyadic.scale n d B).ε:ℝ) < x-y ∧
    4*(8*((B:ℝ)+1)+1) ≤ ((Dyadic.scale n d B).H:ℝ)-x :=
  ⟨lt_of_le_of_lt (scale_gap n d B) bnd.1,scale_margin c size bnd.2⟩

variable [DecidableEq U] [DecidableEq K] [DecidableEq R]

theorem rise (data : A.RawData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b)
    (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    (up : (A.solid M F 0 (A.point A.plates.start)).2.2 < (A.solid M F 0 (A.point A.root)).2.2) :
    let d := Sampling.tick (precision (fixedBits n b) b) 3
    let z := (Scan.compile A r k C M F n b).head
    4*(z.ε:ℝ) < (A.solid M F d (A.point A.root)).2.2 -
      (A.solid M F d (A.point A.plates.start)).2.2 ∧
    4*(StripCore.margin A (real2 ∘ C)+1) ≤ (z.H:ℝ) - (A.solid M F d (A.point A.root)).2.2 := by
  intro d z
  let H (x : R) (a : ℝ) := (A.solid M F a (A.point x)).2.2
  have cont (x) : ContinuousAt (H x) 0 := (data.upright.spatial (A.point x)).snd.snd
  have price (x) : SmallRat (baseBits n b) (H x 0) :=
    (A.position_cost (SmallRat.zero 0) data.normal data.rotated (A.point x)).2.2.2.mono
      (PricedData.tree_base (A:=A) (n:=n) capacity 0 (by decide))
  have sync (x) {s : Seeds} {u v : ℝ} (p : Twin s 1 u v) :
      Twin s (baseBits n b) (H x u) (H x v) :=
    (A.position_twin p data.normal data.rotated (A.point x)).2.2.2.mono
      (PricedData.tree_base (A:=A) (n:=n) capacity 1 le_rfl)
  have bnd : ((2:ℝ)^(2*baseBits n b+2))⁻¹ < H A.root d - H A.plates.start d ∧
      H A.root d < (2:ℝ)^(baseBits n b+1) := launch (precision_ok n b) (cont A.root) (cont A.plates.start)
    (sync _) (sync _) (price _) (price _) up
  let count := Fintype.card U + 212*Fintype.card R - 74
  let rad := Scan.radius (Fintype.card U) C
  have rad_eq : (rad:ℝ) = A.radius (real2 ∘ C) := Scan.radius_eq A C
  have rad_cost : SmallRat (radiusBits n (Fintype.card R) (Fintype.card U)) (rad:ℝ) := by
    rw [rad_eq]
    exact A.radius_cost data.original
  have ze : z = Dyadic.scale (baseBits n b) count rad := rfl
  rw [ze,StripCore.margin,← rad_eq]
  exact fit_scale (n:=baseBits n b) (d:=count) (x:=H A.root d) (y:=H A.plates.start d)
    rad_cost (margin_bits capacity) bnd

end VertexDecision.Universal.Shear
