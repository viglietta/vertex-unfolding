import VertexDecision.Incline

noncomputable section
namespace VertexDecision.DiskSection

open Flare DiskMap DiskArms Separation

def barrier (q i : ℝ) := center q i + 1/(2*q)

theorem center_bound {q i : ℝ} (a : 1 ≤ i) (b : i ≤ q) :
    |center q i| ≤ 1/2 := by
  have qp : 0 < q := by linarith only [a,b]
  have k : center q i * (2*q) = 2*i-q-1 := div_mul_cancel₀ _ (by positivity)
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < 2*q by positivity)
    linarith only [a,k]
  · apply le_of_mul_le_mul_right _ (show 0 < 2*q by positivity)
    linarith only [b,k]

theorem barrier_bounds {q i j u v : ℝ} (many : 1 ≤ q) (earlier : i+1 ≤ j)
    (a : 20*q*|u-center q i| ≤ 1) (b : 20*q*|v-center q j| ≤ 1) :
    u+1/(3*q) ≤ barrier q i ∧ barrier q i ≤ v-1/(3*q) := by
  have qp : 0 < q := by linarith only [many]
  have ci : center q i*(2*q) = 2*i-q-1 := div_mul_cancel₀ _ (by positivity)
  have cj : center q j*(2*q) = 2*j-q-1 := div_mul_cancel₀ _ (by positivity)
  have k : (1/(3*q))*(3*q) = 1 := div_mul_cancel₀ _ (by positivity)
  have l : (1/(2*q))*(2*q) = 1 := div_mul_cancel₀ _ (by positivity)
  unfold barrier
  constructor
  · apply le_of_mul_le_mul_right _ qp
    linarith only [a,ci,k,l,mul_le_mul_of_nonneg_right (le_abs_self (u-center q i)) qp.le]
  · apply le_of_mul_le_mul_right _ qp
    linarith only [b,ci,cj,k,l,earlier,mul_le_mul_of_nonneg_right (neg_le_abs (v-center q j)) qp.le]

variable {F D : Type} {M q : ℝ} {walls : F → V3 → Prop} {rim : D → Fin 3 → V3}

structure Frames (walls : F → V3 → Prop) (rim : D → Fin 3 → V3) : Prop where
  planar : ∀ f, FlatFace {p | walls f p}
  neighbors : ∀ d i j, i ≠ j → ∃! f, walls f (rim d i) ∧ walls f (rim d j)

structure Spacing (M q : ℝ) (walls : F → V3 → Prop) (rim : D → Fin 3 → V3)
    (rank : D → ℝ) : Prop where
  big : 10000 ≤ M
  many : 1 ≤ q
  index : ∀ d, 1 ≤ rank d ∧ rank d ≤ q
  order : ∀ d e, d ≠ e → rank d+1 ≤ rank e ∨ rank e+1 ≤ rank d
  mounted : ∀ d, ∃ g, Ready M q (rim d) g
  screens : ∀ f d, Screen M {p | walls f p} (Set.range (rim d))
  separate : ∀ d e, rank d+1 ≤ rank e → ∃ k, 120*M*q*|k| ≤ 1 ∧ ∀ i j,
    let l := divider k (barrier q (rank d))
    l.atPt (rim d i) < l.atPt (rim e j)

structure Placed (M q : ℝ) (walls : F → V3 → Prop) (u : Fin 3 → V3)
    (i : ℝ) (σ : Order) (c : Chart) : Prop where
  exact : c.anchor = u ∘ σ
  scale : c.M = M
  valid : c.Valid q
  close : 20*q*|c.drift-center q i| ≤ 1
  across : ∀ f j, changing j → walls f (c.foot j) → walls f (c.foot (next j)) →
    ∀ t, 0 < t → ∀ W, Across (walls f) (c.panel t W (side j))

variable {rank : D → ℝ}

theorem Spacing.place_grid (s : Spacing M q walls rim rank) (f : Frames walls rim) (d : D) :
    ∃ (σ : Order) (c : Chart), Placed M q walls (rim d) (rank d) σ c ∧
      ∃ j : Fin 4, c.drift = center q (rank d)+j.val/(60*q) := by
  classical
  obtain ⟨g,ready⟩ := s.mounted d
  have central := center_bound (s.index d).1 (s.index d).2
  obtain ⟨σ,c,exact',scale,drift,ok⟩ := ready.chart s.big s.many central
  have names (j) : c.foot j = rim d (σ (orig j)) := by rw [c.foot_eq,exact']; rfl
  have pick (j) (e : changing j) : ∃! a, walls a (c.foot j) ∧ walls a (c.foot (next j)) := by
    rw [names,names]
    exact f.neighbors d _ _ (σ.injective.ne e)
  let _ : Nonempty F := (f.neighbors d 0 1 (by decide)).exists.nonempty
  choose! a both uniq using pick
  obtain ⟨j,good,close,across⟩ := ok.fit (drift.symm ▸ central)
    (fun i => walls (a i)) both (fun i _ => f.planar _)
  refine ⟨σ,c.vary (c.trial q j),⟨exact',scale,good,?_,?_⟩,j,?_⟩
  · rw [← drift]
    exact close
  · intro w i e h1 h2 t tp W
    rw [uniq i e w ⟨h1,h2⟩]
    exact across i e t tp W
  · rw [← drift]
    rfl

theorem Spacing.place (s : Spacing M q walls rim rank) (f : Frames walls rim) (d : D) :
    ∃ (σ : Order) (c : Chart), Placed M q walls (rim d) (rank d) σ c := by
  obtain ⟨σ,c,ok,_⟩ := s.place_grid f d
  exact ⟨σ,c,ok⟩

end VertexDecision.DiskSection
