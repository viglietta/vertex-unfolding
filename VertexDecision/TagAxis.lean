import VertexDecision.SpanLimit
import VertexDecision.ExactBoard

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate
open scoped Classical

variable {s : ℝ} {x y z : V2} {xs : List V2}

theorem follow {W : V2 → V2 → Prop} (ring : Perimeter xs) (e : xs.head? = some z)
    (g : Trail W xs z) (a : x ∈ Lock.Plate.corners xs) (b : y ∈ Lock.Plate.corners xs)
    (t : StrictSide (Lock.Plate.corners xs) x y) : W x y := by
  have m := ring.law e g ⟨x,a⟩
  rw [show ring.around ⟨x,a⟩ = (⟨y,b⟩ : Lock.Plate.Corner xs) from ring.follows _ _ t] at m
  exact m

theorem follow0 {W : V2 → V2 → Prop} (ring : Perimeter (0::xs)) (g : Around W 0 xs)
    (a : x ∈ outline xs) (b : y ∈ outline xs) (t : StrictSide (outline xs) x y) :
    W x y := follow ring rfl g a b t

def Leads (v p : V2) (S : Set V2) := ∀ x ∈ S, x ≠ p → dot2 v p < dot2 v x

def tagAxis (s : ℝ) : V2 := ((2/5)/(1+s^2),(2/5)*s/(1+s^2))

theorem tag_axis_metric (s : ℝ) : sq2 (tagAxis s) = tagFactor s := by
  unfold tagAxis sq2 dot2 tagFactor
  field_simp

theorem tag_leads (a : Tiny s) : Leads (tagAxis s) 0 (Lock.Plate.corners (tagList s)) := by
  intro x hx diff
  have h := a.1
  have m := a.sm
  have u := a.tolerance.2.2.2
  have p : 0 < x.1+s*x.2 := by
    rw [tag_set] at hx
    have small : (delta s)^2*s ≤ s/10^16 := by
      linarith [mul_le_mul_of_nonneg_right u h.le]
    have near := mul_le_mul_of_nonneg_right m h.le
    simp only [tagShape,tagNine,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · contradiction
    all_goals (simp only; linarith [sq_nonneg s])
  simp only [dot2,tagAxis,Prod.fst_zero,Prod.snd_zero,mul_zero,zero_add]
  have k : 0 < (2/5)/(1+s^2)*(x.1+s*x.2) := by positivity
  convert k using 1
  ring

theorem tag_fits (a : Tiny s) (q : ScalarQ s) :
    Lens.Fits (tagList s) (tagFactor s) (tagSize s) (fun _ => tagSize s) (tagAxis s) := by
  have p := a.1
  have t : 0 < tagSize s := by unfold tagSize; positivity
  have r := a.tolerance
  have g := tag_strict_short (show 0 < 2*s by positivity) r.2.2.1 (r.2.2.2.trans (by norm_num))
  rw [← rim_set] at g
  have mn : (15:ℝ)/100 ≤ tagFactor s := by
    rw [tagFactor,le_div_iff₀ (by positivity)]
    nlinarith [a.sm]
  have mx : tagFactor s ≤ 4/25 := by
    rw [tagFactor,div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨?_,tag_axis_metric s,by linarith,⟨19*(2*s)/20,by positivity,?_,?_⟩,t,?_⟩
  · unfold tagAxis
    scalar_closure
  · rw [tag_set]
    exact tag_width (by positivity) _
  · apply le_trans _ (mul_le_mul_of_nonneg_right mn (sq_nonneg _))
    unfold tagSize
    nlinarith
  · intro x hx y hy e
    have m := (follow0 (tag_ring a) g hx hy e).2
    rw [min_self]
    apply Lens.projected _ m t
    rw [tag_axis_metric]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right mx (sq_nonneg _))
    unfold tagSize
    nlinarith [sq_pos_of_pos p]

end VertexDecision.Trace.Build
