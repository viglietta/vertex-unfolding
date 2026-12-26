import Flare.Obstruction
import Flare.Local

noncomputable section

namespace Flare.Metric

open Filter Sections

variable {C D F I : Type}

def mesh (core : C → V3 → Prop) (pos : D → Corner → V3) : Face C D Panel → V3 → Prop
  | .inl c => core c
  | .inr (d,s) => fun p => ∃ k ∈ vertices s, pos d k = p

def stretched (t : ℝ) (face : F → V3 → Prop) (f : F) (p : V3) : Prop :=
  ∃ q, face f q ∧ stretch t q = p

def Separate (pos : D → Corner → V3) : Prop :=
  ∀ d e i j, pos d i = pos e j → d = e

structure Rays (pos : ℝ → D → Corner → V3) where
  base : D → Corner → V3
  dir : D → Corner → V3
  shift : D → Corner → ℝ
  far : ∀ L, 0 < L → ∀ d k, ¬rim k → pos L d k = base d k + (L + shift d k) • dir d k
  sign : ∀ d s, (dir d (pair s).1).2.2 * (dir d (pair s).2).2.2 < 0
  support : ∀ d, ∃ a : V3, a.2.2 = 0 ∧ ∀ k, ¬rim k → 0 < dot3 a (dir d k)

variable {pos : ℝ → D → Corner → V3} {core : C → V3 → Prop}

section

variable (p r s : D → V3) (A : D → Sections.Rays)

def position (L : ℝ) (d : D) (k : Corner) : V3 :=
  originAt (p d) (r d) (s d) k + (L + advance k) • (A d).dir (r d - p d) (s d - r d) k

def ofSections
    (sign : ∀ d f, ((A d).dir (r d - p d) (s d - r d) (pair f).1).2.2 *
        ((A d).dir (r d - p d) (s d - r d) (pair f).2).2.2 < 0)
    (support : ∀ d, ∃ a : V3, a.2.2 = 0 ∧ ∀ k, ¬rim k →
        0 < dot3 a ((A d).dir (r d - p d) (s d - r d) k)) :
    Rays (position p r s A) where
  base d := originAt (p d) (r d) (s d)
  dir d := (A d).dir (r d - p d) (s d - r d)
  shift _ := advance
  far _ _ _ _ _ := rfl
  sign := sign
  support := support

theorem panel_iff_placed (t : ℝ) {L : ℝ} (hL : 0 < L) (d : D) (f : Panel) (x : V3) :
    stretched t (mesh core (position p r s A L)) (.inr (d,f)) x ↔
      ((A d).param L hL).placed (stretch t ∘ ((A d).frame (p d) (r d) (s d)).map) f x := by
  constructor
  · rintro ⟨_,⟨k,hk,rfl⟩,rfl⟩
    exact ⟨k,hk,congrArg (stretch t) ((A d).position _ _ _ hL k)⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨_,⟨k,hk,rfl⟩,congrArg (stretch t) ((A d).position _ _ _ hL k).symm⟩

end

theorem Rays.rank (R : Rays pos) (d : D) (s : Panel) :
    Stretch.crossNonzero (R.dir d (pair s).1) (R.dir d (pair s).2) := by
  obtain ⟨a, hz, ha⟩ := R.support d
  obtain ⟨_, _, left, right, _⟩ := pair_spec s
  apply Stretch.cross_of_support (R.sign d s) a.1 a.2.1
  · simpa [dot3, hz] using ha _ left
  · simpa [dot3, hz] using ha _ right

variable [Finite I] (pt : I → V3)

theorem Rays.wide [Finite D] (R : Rays pos) :
    ∀ᶠ t : ℝ in atTop, ∀ B : ℝ, ∀ᶠ L : ℝ in atTop, ∀ i d s,
      Wide3 B (stretch t (pt i)) (stretch t (pos L d (pair s).1))
        (stretch t (pos L d (pair s).2)) := by
  let left (j : I × D × Panel) := (pair j.2.2).1
  let right (j : I × D × Panel) := (pair j.2.2).2
  have h := stretch_wide (fun j : I × D × Panel => pt j.1)
    (fun j => R.base j.2.1 (left j)) (fun j => R.base j.2.1 (right j))
    (fun j => R.dir j.2.1 (left j)) (fun j => R.dir j.2.1 (right j))
    (fun j => R.shift j.2.1 (left j)) (fun j => R.shift j.2.1 (right j))
    (fun j => R.sign j.2.1 j.2.2) (fun j => R.rank j.2.1 j.2.2)
  refine h.mono ?_
  intro t ht B
  refine ((eventually_gt_atTop (0:ℝ)).and (ht B)).mono ?_
  rintro L ⟨hL, w⟩ i d s
  obtain ⟨_, _, a, b, _⟩ := pair_spec s
  rw [R.far L hL d _ a, R.far L hL d _ b]
  exact w (i,d,s)

private theorem diameter (t : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ i j, sq3 (stretch t (pt i) - stretch t (pt j)) ≤ M^2 := by
  have h : ∀ᶠ M : ℝ in atTop, ∀ i j, sq3 (stretch t (pt i) - stretch t (pt j)) ≤ M :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_ge_atTop _
  obtain ⟨M, hM, bound⟩ := ((eventually_gt_atTop (1:ℝ)).and h).exists
  exact ⟨M, by linarith, fun i j => (bound i j).trans (by nlinarith)⟩

private theorem panel_mem (t : ℝ) (d : D) (s : Panel) (k : Corner) {q : D → Corner → V3}
    (h : k ∈ vertices s) :
    stretched t (mesh core q) (.inr (d,s)) (stretch t (q d k)) :=
  ⟨_, ⟨k,h,rfl⟩, rfl⟩

private theorem separate {t : ℝ} (ht : 0 < t) {q : D → Corner → V3} (h : Separate q)
    (d e : D) (f g : Panel) (p : V3)
    (a : stretched t (mesh core q) (.inr (d,f)) p)
    (b : stretched t (mesh core q) (.inr (e,g)) p) : d = e := by
  obtain ⟨x, ⟨i,_,hi⟩, hx⟩ := a
  obtain ⟨y, ⟨j,_,hj⟩, hy⟩ := b
  have eq := (stretch_transports ht.ne').injective (hx.trans hy.symm)
  exact h d e i j (hi.trans (eq.trans hj.symm))

variable [Fintype C] [Fintype D]
  (covered : ∀ c p, core c p → ∃ i, pt i = p)
  (R : Rays pos) (disjoint : ∀ᶠ L : ℝ in atTop, Separate (pos L))

include covered R disjoint in
theorem eventually_bounds :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ L : ℝ in atTop,
      Nonempty (Bounds (stretched t (mesh core (pos L)))) := by
  refine ((eventually_gt_atTop (0:ℝ)).and (R.wide pt)).mono ?_
  rintro t ⟨ht, wide⟩
  obtain ⟨M,hM,bound⟩ := diameter pt t
  let B : ℝ := 2 * Fintype.card C * M + 1
  refine (disjoint.and (wide B)).mono ?_
  rintro L ⟨sep, w⟩
  refine ⟨⟨M, B, hM, by unfold B; linarith, by unfold B; positivity, ?_, separate ht sep, ?_⟩⟩
  · rintro c _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    obtain ⟨i,rfl⟩ := covered c p hp
    obtain ⟨j,rfl⟩ := covered c q hq
    exact bound i j
  · rintro c d s _ ⟨p,hp,rfl⟩ _
    obtain ⟨i,rfl⟩ := covered c p hp
    obtain ⟨a,b,_⟩ := pair_spec s
    exact ⟨_, _, panel_mem t d s _ a, panel_mem t d s _ b, w i d s⟩

end Flare.Metric
