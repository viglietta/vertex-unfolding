import VertexDecision.UniversalOpenPlace

noncomputable section
namespace VertexDecision.Ten.Opening
open Flare Branches Connector Filter _root_.Topology
open Narrow (signX)

variable {r L : ℝ} {m i k : ℕ} {j : Bool} {a : ℕ → Turn} {f : ℝ → ℕ → Turn}

variable {T : Set V2} {δ : ℝ} {t : Turn}

structure Roof (L : ℝ) (T : Set V2) : Prop where
  atPin : 0 ∈ T
  inner : ∀ z ∈ T, 11/20/L*|z.1| ≤ z.2
  outer : ∀ z ∈ T, -9/20 ≤ 17/20/L*z.1 + z.2

theorem Roof.score (h : Roof L T) (p : 0 ≤ L) (j : Bool) : ∀ z ∈ T, base j ≤ dot2 (normal L j) z := by
  intro z hz
  cases j
  · simpa [dot2,normal,gain,base,signX] using h.outer _ hz
  have b : 11/20/L*z.1 ≤ z.2 := by
    exact (mul_le_mul_of_nonneg_left (le_abs_self z.1) (by positivity)).trans (h.inner _ hz)
  simp [dot2,normal,gain,base,signX]
  linarith only [b]

theorem Roof.above (h : Roof L T) (big : 40000 ≤ L) (near : Retreat.near δ t)
    (small : δ < 11/40/L) :
    ∀ z ∈ t.act '' T, 0 ≤ z.2 := by
  rintro _ ⟨x,hx,rfl⟩
  have lp : 0 < L := by linarith
  have p := h.inner _ hx
  have b : 0 ≤ x.2 := le_trans (by positivity) p
  have u := mul_le_mul_of_nonneg_right near.1 b
  have v := mul_le_mul_of_nonneg_right (near.2.trans small).le (abs_nonneg x.1)
  rw [← abs_mul] at v
  change 0 ≤ t.s*x.1 + t.c*x.2
  rw [show 11/40/L = 1/2*(11/20/L) by ring] at v
  linarith only [(abs_le.mp v).1,p,b,u]

theorem center_low (big : 40000 ≤ L) :
    (0:V2) ∈ center L ∧ center L ⊆ sharp (0,-1) := by
  refine ⟨⟨2,rfl⟩,?_⟩
  rintro _ ⟨n,rfl⟩
  have h := (design big).1
  by_cases e : n = 2
  · subst n
    exact Or.inl rfl
  right
  fin_cases n <;> norm_num at e <;> norm_num [plate,dot2] <;>
    linarith only [big,h.lo,h.hi,h.lo',h.hi',h.p,h.u,h.p',h.u']

theorem small_turn (near : Retreat.near δ t) :
    dist ((t.c,t.s):V2) ((1,0):V2) < δ := by
  have c : 0 ≤ t.c := by linarith only [near.1]
  have u := WeakPrecision.cos_le t
  have a : 1-t.c ≤ |t.s| := by
    nlinarith only [t.unit,sq_abs t.s,abs_nonneg t.s,mul_nonneg c (sub_nonneg.mpr u)]
  rw [Prod.dist_eq]
  simp only [Real.dist_eq,sub_zero,max_lt_iff]
  rw [abs_of_nonpos (sub_nonpos.mpr u)]
  exact ⟨by linarith only [near.2,a],near.2⟩

theorem preserve_line {z n : V2} {u : ℝ} (b : dot2 n z < u) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t : Turn, Retreat.near δ t → dot2 (t.act n) z < u := by
  let g (x : V2) := dot2 (x.1*n.1-x.2*n.2,x.2*n.1+x.1*n.2) z
  have cont : Continuous g := by unfold g dot2; fun_prop
  have h : g (1,0) < u := by simpa [g] using b
  obtain ⟨d,p,r⟩ := Metric.eventually_nhds_iff.mp (cont.continuousAt.eventually (gt_mem_nhds h))
  filter_upwards [(gt_mem_nhds p).filter_mono nhdsWithin_le_nhds] with δ v
  intro t a
  exact r ((small_turn a).trans v)

structure Allowed (m : ℕ) (L : ℝ) (a : ℕ → Turn) (δ : ℝ) : Prop extends Decorated m L a where
  pos : 0 < δ
  small : δ < 11/40/L
  free : ∀ j i, i ≤ m+2 → ∀ z ∈ points m L j a i, ∀ t : Turn, Retreat.near δ t →
    dot2 (t.act (normal L j)) z < base j

theorem Decorated.arc (h : Decorated m L a) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, Allowed m L a δ := by
  have s : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j, ∀ i : Fin (m+3), ∀ z ∈ points m L j a i, ∀ t : Turn,
      Retreat.near δ t → dot2 (t.act (normal L j)) z < base j := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
    have finite : (points m L j a i).Finite := by
      rw [points,live (by omega)]
      exact (row_finite _ _ _).image _
    exact finite.eventually_all.mpr fun z hz => preserve_line (h.low j i (by omega) z hz)
  have q : 0 < L := by linarith only [h.big]
  filter_upwards [s,self_mem_nhdsWithin,(gt_mem_nhds (show 0 < 11/40/L by positivity)).filter_mono
    nhdsWithin_le_nhds] with δ b e r
  exact ⟨h,e,r,fun j i hi => b j ⟨i,by omega⟩⟩

theorem Allowed.base_pin (u : Allowed m L a δ) (h : Roof L T) (near : Retreat.near δ t) :
    convexHull ℝ (center L) ∩ convexHull ℝ (t.act '' T) = {0} := by
  obtain ⟨p,b⟩ := center_low u.big
  refine single (0,-1) p ⟨0,h.atPin,?_⟩ b ?_
  · ext <;> simp [Turn.act]
  intro x hx
  simpa [dot2] using h.above u.big near u.small x hx

theorem Allowed.row_clear (u : Allowed m L a δ) (h : Roof L T) (near : Retreat.near δ t)
    (j : Bool) (hi : i ≤ m+2) :
    Disjoint (convexHull ℝ (points m L j a i)) (convexHull ℝ (t.act '' T)) := by
  refine split_line (t.act (normal L j)) (base j) (fun z hz => u.free j i hi z hz t near) ?_
  rintro _ ⟨x,hx,rfl⟩
  have e : dot2 (t.act (normal L j)) (t.act x) = dot2 (normal L j) x := by
    simp only [Turn.act,dot2]
    linear_combination ((normal L j).1*x.1+(normal L j).2*x.2)*t.unit
  rw [e]
  exact h.score (by linarith only [u.big]) j x hx

end VertexDecision.Ten.Opening
