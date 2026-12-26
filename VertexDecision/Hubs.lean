import VertexDecision.Nudge
import VertexDecision.Roof

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Flare.Plane Filter _root_.Topology
open scoped Classical

variable {V T P : Type} (L : Outline V T P) (low : V → V2)

def atLow (s : Side T) := low (L.base s)
abbrev Oriented := ∀ s, 0 < Cell.turn (L.atLow low s)
  (L.atLow low (turn s)) (L.atLow low (prev s))

def Central (s : Side T) (p : V2) := Cell.Balanced (L.atLow low s)
  (L.atLow low (turn s)) (L.atLow low (prev s)) p

structure Hubs (h : Side T → V2) : Prop where
  inner : ∀ s, L.Central low s (h s)
  inside : ∀ s, 0 < Cell.turn (h s) (h (turn s)) (h (prev s))
  sector : ∀ s, 0 < Cell.turn (L.atLow low s) (h s) (h (prev s))

variable {L low} {K : Subfield ℝ}

theorem centers (pos : L.Oriented low) (q : ∀ i, Cell.Defined K (low i)) :
    ∃ x : T → V2, (∀ t, Cell.Defined K (x t)) ∧ ∀ s, L.Central low s (x s.2) := by
  have one (t : T) : ∃ y, Cell.Defined K y ∧ L.Central low (0,t) y :=
    Cell.balanced_exists (pos (0,t)) (q _) (q _) (q _)
  choose x defn test using one
  refine ⟨x,defn,?_⟩
  rintro ⟨i,t⟩
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl|rfl|rfl
  · exact test t
  · exact Cell.Balanced.rotate (test t)
  · exact Cell.Balanced.rotate (Cell.Balanced.rotate (test t))

theorem centers_generic [Fintype T] {J : Type} [Finite J]
    (pos : L.Oriented low) (q : ∀ i, Cell.Defined K (low i)) (seen : J → ℝ) :
    ∃ x : T → V2, (∀ t, Cell.Defined K (x t)) ∧ Function.Injective (fun t => (x t).1) ∧
      (∀ t j, (x t).1 ≠ seen j) ∧ ∀ s, L.Central low s (x s.2) := by
  obtain ⟨x,f,h⟩ := centers pos q
  refine Cell.nudge_generic K x seen f (fun y => ∀ s, L.Central low s (y s.2)) ?_
  intro r
  refine eventually_all.mpr fun s => ?_
  exact Cell.stable_balanced continuous_const continuous_const continuous_const
    (show Continuous (fun d => Cell.nudge x r d s.2) from by unfold Cell.nudge; fun_prop)
    (by simpa [Central] using h s)

def minusCopy (a x : V2) (d : ℝ) := x + d • (x-a)

private theorem corner_keep {a b c x : V2} (h : Cell.Fan x a b c) :
    ∀ᶠ d in 𝓝 (0:ℝ), 0 < d → 0 < Cell.turn a (minusCopy c x d) (minusCopy b x d) := by
  let score (d : ℝ) := Cell.turn x a b + Cell.turn x c a - d * Cell.turn x b c
  have init : 0 < score 0 := by simpa [score] using add_pos h.1 h.2.2
  have cont : Continuous score := by unfold score; fun_prop
  filter_upwards [Cell.keep_pos cont init] with d hgood hd
  have e : Cell.turn a (minusCopy c x d) (minusCopy b x d) = d * score d := by
    simp [minusCopy,score,Cell.turn,det]; ring
  rw [e]
  exact mul_pos hd hgood

private theorem copy_inner {a b c x : V2} (h : Cell.Fan x a b c) {d : ℝ} (hd : 0 < d) :
    0 < Cell.turn (minusCopy c x d) (minusCopy a x d) (minusCopy b x d) := by
  have e : Cell.turn (minusCopy c x d) (minusCopy a x d) (minusCopy b x d) =
      d^2 * Cell.turn a b c := by
    simp [minusCopy,Cell.turn,det]; ring
  rw [e]
  exact mul_pos (pow_pos hd _) h.total

def mini (L : Outline V T P) (low : V → V2) (x : T → V2) (d : ℝ) (s : Side T) :=
  minusCopy (L.atLow low (prev s)) (x s.2) d

theorem opening [Finite T] {x : T → V2} (central : ∀ s, L.Central low s (x s.2)) :
    ∀ᶠ d in 𝓝 (0:ℝ), 0 < d → L.Hubs low (L.mini low x d) := by
  have h1 : ∀ᶠ d in 𝓝 (0:ℝ), ∀ s, L.Central low s (L.mini low x d s) := by
    refine eventually_all.mpr fun s => ?_
    exact Cell.stable_balanced continuous_const continuous_const continuous_const
      (show Continuous (fun d => L.mini low x d s) from by unfold mini minusCopy; fun_prop)
      (by simpa [Central,mini,minusCopy] using central s)
  have h2 : ∀ᶠ d in 𝓝 (0:ℝ), ∀ s, 0 < d → 0 < Cell.turn (L.atLow low s)
      (L.mini low x d s) (L.mini low x d (prev s)) := by
    refine eventually_all.mpr fun s => ?_
    have f : prev (prev s) = turn s := by
      exact Prod.ext ((by decide : ∀ j : Fin 3, j + 2 + 2 = j + 1) s.1) rfl
    unfold mini
    rw [f]
    exact corner_keep (Cell.Balanced.inner (central s))
  filter_upwards [h1,h2] with d hi hs hd
  refine ⟨hi,fun s => ?_,fun s => hs s hd⟩
  have f : prev (prev s) = turn s := by
    exact Prod.ext ((by decide : ∀ j : Fin 3, j + 2 + 2 = j + 1) s.1) rfl
  unfold mini
  rw [prev_turn,f]
  exact copy_inner (Cell.Balanced.inner (central s)) hd

theorem Hubs.keep [Finite T] {h : ℝ → Side T → V2} {p : ℝ → V → V2}
    (pos : L.Hubs (p 0) (h 0))
    (hp : ∀ v, Continuous (fun d => p d v)) (hc : ∀ i, Continuous (fun d => h d i)) :
    ∀ᶠ d in 𝓝 (0:ℝ), L.Hubs (p d) (h d) := by
  have h1 : ∀ᶠ d in 𝓝 (0:ℝ), ∀ s, L.Central (p d) s (h d s) :=
    eventually_all.mpr fun s =>
      Cell.stable_balanced (hp _) (hp _) (hp _) (hc s) (pos.inner s)
  have h2 : ∀ᶠ d in 𝓝 (0:ℝ), ∀ s, 0 < Cell.turn (h d s) (h d (turn s)) (h d (prev s)) := by
    refine eventually_all.mpr fun s => Cell.keep_pos ?_ (pos.inside s)
    unfold Cell.turn det
    fun_prop
  have h3 : ∀ᶠ d in 𝓝 (0:ℝ), ∀ s, 0 < Cell.turn (L.atLow (p d) s)
      (h d s) (h d (prev s)) := by
    refine eventually_all.mpr fun s => Cell.keep_pos ?_ (pos.sector s)
    unfold Cell.turn det atLow
    fun_prop
  filter_upwards [h1,h2,h3] with d i j k
  exact ⟨i,j,k⟩

theorem hubs_generic [Fintype T] {J : Type} [Finite J]
    (pos : L.Oriented low) (q : ∀ i, Cell.Defined K (low i)) (seen : J → ℝ) :
    ∃ h : Side T → V2, (∀ i, Cell.Defined K (h i)) ∧ Function.Injective (fun i => (h i).1) ∧
      (∀ i j, (h i).1 ≠ seen j) ∧ L.Hubs low h := by
  obtain ⟨x,f,hx⟩ := centers pos q
  obtain ⟨d,hd,m,good⟩ := Cell.choose_small K (opening hx)
  let y := L.mini low x d
  have e (s) : Cell.Defined K (y s) := (f s.2).add (((f s.2).sub (q _)).scale m)
  refine Cell.nudge_generic K y seen e (L.Hubs low) ?_
  intro r
  exact Hubs.keep (p := fun _ => low) (h := Cell.nudge y r) (by simpa [y] using good hd)
    (fun _ => continuous_const) (fun i => by unfold Cell.nudge; fun_prop)

theorem flip_positive {a b u v : V2} (hu : Cell.Faces a b u) (hv : Cell.Faces b a v) :
    0 < Cell.turn a v u := by
  have e : sq2 (b-a) * Cell.turn a v u =
      dot2 (b-a) (v-a) * Cell.turn u a b + dot2 (b-a) (u-a) * Cell.turn v b a := by
    simp [sq2,dot2,Cell.turn,det]; ring
  have z := add_pos (mul_pos hv.2.2 hu.1) (mul_pos hu.2.1 hv.1)
  rw [← e] at z
  exact pos_of_mul_pos_right z (by
    unfold sq2 dot2; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

theorem Hubs.flip {h : Side T → V2} (p : L.Hubs low h) {s : Side T}
    (ne : L.mate s ≠ s) : 0 < Cell.turn (L.atLow low s) (h (L.mate s)) (h s) := by
  apply flip_positive (p.inner s).1
  have k := (p.inner (L.mate s)).1
  unfold atLow at *
  rw [L.ends s ne,← L.ends (L.mate s) (L.mate_free ne),L.reverse] at k
  exact k

end VertexDecision.Cap.Outline
