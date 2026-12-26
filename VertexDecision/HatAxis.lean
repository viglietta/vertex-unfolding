import VertexDecision.LinkAxis

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate
open scoped Classical

variable {s : ℝ}

def hatAxis : V2 := (3/25,4/25)

theorem hat_leads (h : Tiny s) : Leads hatAxis 0 (Descriptor.pendant.cornerSet s) := by
  intro x hx d
  let t := delta s
  have p : 0 < t := h.tolerance.1
  have a : t ≤ 1/10^12 := h.tolerance.2.1
  have b : t^2 ≤ t/100 := by nlinarith
  have c : trim t ≤ t/100 := by
    have u : t^3 ≤ t/100 := by nlinarith [mul_le_mul_of_nonneg_right b p.le]
    unfold trim
    exact (mul_le_of_le_one_right (by positivity) (by linarith)).trans u
  change x ∈ outline (pendant t) at hx
  simp only [outline,Lock.Plate.corners,Set.mem_ofPred_eq,pendant,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · contradiction
  all_goals simp only [dot2,hatAxis,E,N,Prod.fst_zero,Prod.snd_zero]
  all_goals linarith [sq_nonneg t]

theorem hat_rim (h : Tiny s) :
    Around (fun x y => x = 0 ∨ y = 0 → sq2 (y-x) < (2*delta s)^2) 0 (pendant (delta s)) := by
  let t := delta s
  have p : 0 < t := h.tolerance.1
  have a : t ≤ 1/100 := h.tolerance.2.1.trans (by norm_num)
  have e := pendant_tip p a
  have nz : t ≠ 0 := p.ne'
  have u : (2:ℝ)/3 + 2*t^2/9 ≠ 0 := ne_of_gt (by positivity)
  have rev : sq2 (0-(-trim t,t)) < (2*t)^2 := by simpa [sq2,dot2] using e.2
  change Around _ 0 (pendant t)
  simp [Around,Along,pendant,E,N,Prod.ext_iff,t,nz,u,e.1]
  simpa [t] using rev

theorem hat_fit (h : Tiny s) :
    Lens.Fits (Descriptor.pendant.outlineAt s) (Descriptor.pendant.factor s)
      (Descriptor.pendant.widthAt s) (Descriptor.pendant.budget s) hatAxis := by
  have w : sq2 hatAxis = 1/25 := by norm_num [sq2,dot2,hatAxis]
  have a := h.tolerance
  have rim := pendant_strict_short a.1 (a.2.1.trans (by norm_num))
  have r := Descriptor.ring h (d := .pendant) trivial
  refine ⟨?_,w,show 0 < (1:ℝ)/25 by norm_num,
    ⟨7/10,by norm_num,pendant_width _,by norm_num [Descriptor.widthAt,Descriptor.factor]⟩,
    show 0 < (1:ℝ)/8 by norm_num,?_⟩
  · unfold hatAxis
    scalar_closure
  intro x hx y hy e
  have f := (follow0 r rim hx hy e).2
  have b (z : V2) : Descriptor.pendant.budget s z = if z = 0 then plankSize else 1/8 := by
    simp only [Descriptor.budget,Descriptor.large,Descriptor.tip,Bool.false_eq_true,ite_false,true_and,Descriptor.widthAt,min_eq_right (size_order h).2.2.2.1]
  rw [b,b]
  by_cases g : x = 0 ∨ y = 0
  · have t := follow0 r (hat_rim h) hx hy e g
    have small : |dot2 hatAxis x - dot2 hatAxis y| < plankSize := by
      apply Lens.projected _ t.le (by norm_num [plankSize,thin])
      rw [w]
      unfold plankSize thin
      nlinarith [a.1,a.2.1]
    have k := small.trans_le (size_order h).2.2.2.1
    split_ifs <;> exact lt_min (by assumption) (by assumption)
  · rw [ite_eq_right (not_or.mp g).1,ite_eq_right (not_or.mp g).2,min_self]
    exact Lens.projected (by rw [w]; norm_num) f (by norm_num)

end VertexDecision.Trace.Build
