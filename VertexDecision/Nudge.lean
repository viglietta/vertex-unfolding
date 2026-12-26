import VertexDecision.Altitude
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Order.LeftRightNhds

noncomputable section
namespace VertexDecision.Cell
open Flare Flare.Plane Filter _root_.Topology
open scoped Classical

theorem choose_small (K : Subfield ℝ) {p : ℝ → Prop}
    (h : ∀ᶠ d in 𝓝 (0:ℝ), p d) : ∃ d : ℝ, 0 < d ∧ d ∈ K ∧ p d := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨n,e⟩ := exists_nat_one_div_lt hr
  have hn : 0 < 1 / ((n:ℝ)+1) := by positivity
  exact ⟨_,hn,K.div_mem K.one_mem (K.add_mem (natCast_mem K _) K.one_mem),sub
    (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hn] using e)⟩

theorem keep_pos {f : ℝ → ℝ} (c : Continuous f) (h : 0 < f 0) :
    ∀ᶠ d in 𝓝 (0:ℝ), 0 < f d :=
  continuousAt_const.eventually_lt c.continuousAt h

variable {I J : Type}
def nudge (x : I → V2) (r : I → ℕ) (d : ℝ) (i : I) : V2 :=
  ((x i).1 + r i * d,(x i).2)

@[simp] theorem nudge_zero (x : I → V2) (r : I → ℕ) : nudge x r 0 = x := by
  funext i
  simp [nudge]

private theorem nudge_keep {u v a b : ℝ} (ne : u ≠ v ∨ a ≠ b) :
    ∀ᶠ d in 𝓝 (0:ℝ), 0 < d → u + a*d ≠ v + b*d := by
  by_cases e : u = v
  · subst v
    exact Eventually.of_forall fun d hd k =>
      (ne.resolve_left (not_not.mpr rfl)) (mul_right_cancel₀ hd.ne' (add_left_cancel k))
  · have c : Continuous (fun d : ℝ => u + a*d - (v + b*d)) := by fun_prop
    have h := c.continuousAt.eventually_ne (y := 0) (x := 0) (by simpa using sub_ne_zero.mpr e)
    exact h.mono (fun _ k _ l => k (sub_eq_zero.mpr l))

theorem nudge_generic [Fintype I] [Finite J] (K : Subfield ℝ)
    (x : I → V2) (seen : J → ℝ) (q : ∀ i, Defined K (x i))
    (p : (I → V2) → Prop)
    (stable : ∀ r : I → ℕ, ∀ᶠ d in 𝓝 (0:ℝ), p (nudge x r d)) :
    ∃ y, (∀ i, Defined K (y i)) ∧ Function.Injective (fun i => (y i).1) ∧
      (∀ i j, (y i).1 ≠ seen j) ∧ p y := by
  let r (i : I) := (Fintype.equivFin I i).val + 1
  have ins : ∀ᶠ d in 𝓝 (0:ℝ), ∀ i j, i ≠ j → 0 < d →
      (nudge x r d i).1 ≠ (nudge x r d j).1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ h => (h e).elim
    have ne : (r i : ℝ) ≠ (r j : ℝ) := by
      exact_mod_cast (show r i ≠ r j from fun t =>
        e ((Fintype.equivFin I).injective (Fin.ext (Nat.add_right_cancel t))))
    exact (nudge_keep (u := (x i).1) (v := (x j).1) (.inr ne)).mono fun _ h _ => h
  have out : ∀ᶠ d in 𝓝 (0:ℝ), ∀ i j, 0 < d → (nudge x r d i).1 ≠ seen j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have ne : (r i : ℝ) ≠ 0 := by unfold r; positivity
    simpa [nudge] using nudge_keep (u := (x i).1) (v := seen j) (.inr ne)
  obtain ⟨d,pos,mem,h,f,g⟩ := choose_small K ((stable r).and (ins.and out))
  exact ⟨nudge x r d,fun i => ⟨K.add_mem (q i).1 (K.mul_mem (natCast_mem K _) mem),(q i).2⟩,
    fun i j e => by_contra fun n => f i j n pos e,fun i j => g i j pos,h⟩

theorem stable_faces {a b x : ℝ → V2}
    (ca : Continuous a) (cb : Continuous b) (cx : Continuous x)
    (h : Faces (a 0) (b 0) (x 0)) :
    ∀ᶠ d in 𝓝 (0:ℝ), Faces (a d) (b d) (x d) := by
  unfold Faces turn det dot2
  exact (keep_pos (by fun_prop) h.1).and
    ((keep_pos (by fun_prop) h.2.1).and (keep_pos (by fun_prop) h.2.2))

theorem stable_balanced {a b c x : ℝ → V2}
    (ca : Continuous a) (cb : Continuous b) (cc : Continuous c) (cx : Continuous x)
    (h : Balanced (a 0) (b 0) (c 0) (x 0)) :
    ∀ᶠ d in 𝓝 (0:ℝ), Balanced (a d) (b d) (c d) (x d) :=
  (stable_faces ca cb cx h.1).and ((stable_faces cb cc cx h.2.1).and
    (stable_faces cc ca cx h.2.2))

end VertexDecision.Cell
