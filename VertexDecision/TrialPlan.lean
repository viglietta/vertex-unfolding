import VertexDecision.TrialPrinter
noncomputable section
namespace VertexDecision.DiskSection
open Flare Cap DiskArms
open Branches (Box diskHeight)
open scoped Classical

variable {D U E : Type} {n : ℕ}

variable [Fintype D] {G : Links D E} {s : E} {M q t : ℝ} {rank : D → ℝ} {b : Batch D}
    {walls : Shell.Core U E → V3 → Prop} {rim : D → Fin 3 → V3} {r : Seats G}

theorem Kit.schedule_at (k : Kit M q t rationals walls rim rank b r s)
    (charts : ∀ d, (b.chart d).Priced n) (hq : SmallRat n q) (ht : SmallRat n t)
    (hw : ∀ e x, walls (Shell.filler e) x → SmallRat3 n x) (j : D → Fin 29)
    (safe : ∀ d, (b.chart d).Avoids t (b.W d))
    (eq : ∀ d, b.W d = (b.chart d).candidate q
      (diskHeight (armBits n) (Fintype.card D) (k.stock.depth d)) (j d)) :
    k.stock.Schedule (armBits n) b.W ∧ ∀ d, SmallRat3 (diskBits n (Fintype.card D)) (b.W d) := by
  have tsmall (d) : SmallRat n (b.t d) := (k.same d).symm ▸ ht
  have origin (d) := ((charts d).origin.mono (show n ≤ armBits n by unfold armBits; omega)).box
  let T (d : D) := diskHeight (armBits n) (Fintype.card D) (k.stock.depth d)
  have large (d) : b.t d < T d := diskHeight_high
    ((tsmall d).mono (show n ≤ armBits n by unfold armBits; omega)) (k.stock.toDock.depth_pos d)
  have cost (d) : SmallRat3 (diskBits n (Fintype.card D)) (b.W d) := by
    rw [eq d]
    exact (charts d).tip hq (k.stock.toDock.depth_le d) (j d)
  refine ⟨⟨origin,?_,?_,?_,?_,?_,?_,?_⟩,cost⟩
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
  · exact fun d => ⟨⟨T d,large d,j d,eq d,(k.same d).symm ▸ safe d⟩,(cost d).rational⟩
  · intro d
    rw [eq d]
    exact (k.valid.ready d).valid.tall diskHeight.pos (j d)
  · intro d
    rw [eq d]
    exact (k.valid.ready d).valid.box ((origin d).mono diskHeight.first) (j d)

end VertexDecision.DiskSection
