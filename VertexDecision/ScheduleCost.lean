import VertexDecision.ChartCost
import VertexDecision.HeightRoot

noncomputable section
namespace VertexDecision.DiskSection
open Flare Cap DiskArms
open Branches (Box diskHeight)
open scoped Classical

variable {D U E : Type} {n : ℕ}

theorem Chart.Valid.box {c : Chart} {q T : ℝ} (ok : c.Valid q)
    (o : Box T c.O) (j : Fin 29) : Box (4*T) (c.candidate q T j) := by
  have tp := (abs_nonneg _).trans o.X
  have z (x v : ℝ) (h : |x| ≤ T) (e : |v| ≤ 2) : |x+T*v| ≤ 4*T := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg tp]
    linarith only [h,mul_le_mul_of_nonneg_left e tp,tp]
  have v := ok.tip_rate j
  rw [c.candidate_ray]
  refine ⟨z _ _ o.X (by simp [velocity]),z _ _ o.Y (v.cross.trans (by norm_num)),
    z _ _ o.Z ?_⟩
  exact (abs_le.mpr ⟨by linarith only [(abs_le.mp v.rise).1],by linarith only [(abs_le.mp v.rise).2]⟩)

theorem diskHeight_high {d k : ℕ} {t : ℝ} (ht : SmallRat n t) (e : 0 < k) :
    t < diskHeight n d k := by
  cases k with
  | zero => omega
  | succ k =>
    have h := (le_abs_self t).trans ht.le
    exact lt_of_lt_of_le (by linarith only [h,show 0 < (2:ℝ)^n by positivity] :
      t < 200*(2:ℝ)^n) diskHeight.far

variable [Fintype D] {G : Links D E} {s : E} {M q t : ℝ} {rank : D → ℝ} {b : Batch D}
    {walls : Shell.Core U E → V3 → Prop} {rim : D → Fin 3 → V3} {r : Seats G}

theorem Kit.schedule (k : Kit M q t rationals walls rim rank b r s)
    (charts : ∀ d, (b.chart d).Priced n) (hq : SmallRat n q) (ht : SmallRat n t)
    (hw : ∀ e x, walls (Shell.filler e) x → SmallRat3 n x) :
    ∃ W, k.stock.Schedule (armBits n) W ∧ ∀ d, SmallRat3 (diskBits n (Fintype.card D)) (W d) := by
  have tsmall (d) : SmallRat n (b.t d) := (k.same d).symm ▸ ht
  have origin (d) := ((charts d).origin.mono (show n ≤ armBits n by unfold armBits; omega)).box
  let T (d : D) := diskHeight (armBits n) (Fintype.card D) (k.stock.depth d)
  have large (d) : b.t d < T d := diskHeight_high
    ((tsmall d).mono (show n ≤ armBits n by unfold armBits; omega)) (k.stock.toDock.depth_pos d)
  have qp : 0 < q := by linarith only [k.valid.space.many]
  choose j good using fun d =>
    (b.chart d).grid_avoids (k.valid.positive d) (large d) qp
  let W (d) := (b.chart d).candidate q (T d) (j d)
  have cost (d) : SmallRat3 (diskBits n (Fintype.card D)) (W d) :=
    (charts d).tip hq (k.stock.toDock.depth_le d) (j d)
  refine ⟨W,⟨origin,?_,?_,?_,?_,?_,?_,?_⟩,cost⟩
  · exact fun d i => ((charts d).point (tsmall d) i).box
  · exact fun d i => ((charts d).point (tsmall d) (next i)).box
  · intro d i x hx
    change (b.chart d).lateral (b.t d) i x at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact (((charts d).foot _).mono (show n ≤ armBits n by unfold armBits; omega)).box
    · exact (((charts d).foot _).mono (show n ≤ armBits n by unfold armBits; omega)).box
    · exact ((charts d).point (tsmall d) _).box
    · exact ((charts d).point (tsmall d) _).box
  · exact fun e x h => ((hw e x h).mono (show n ≤ armBits n by unfold armBits; omega)).box
  · exact fun d => ⟨⟨T d,large d,j d,rfl,good d⟩,(cost d).rational⟩
  · exact fun d => (k.valid.ready d).valid.tall diskHeight.pos (j d)
  · exact fun d => (k.valid.ready d).valid.box ((origin d).mono diskHeight.first) (j d)

end VertexDecision.DiskSection
