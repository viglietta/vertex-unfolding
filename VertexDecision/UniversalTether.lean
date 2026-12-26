import VertexDecision.UniversalScreen
import VertexDecision.Front

noncomputable section
namespace VertexDecision.Universal
open Flare Slide

variable {p u v b : V2} {s : ℝ}

theorem small_key (hs : 0 < s) (sm : s ≤ 1/10000)
    (tip : Tips s p u v) (axes : Axes u v)
    (pos : Near (3*s^2) p)
    (outside : ¬ Near (1/400) (p - (8:ℝ) • u + s^2 • v - ((8,-s^2) : V2))) :
    Slide.Branches s p u v := by
  have y := (tip.coarse axes hs sm pos).2
  have x : (1-3*s)^2 ≤ u.1^2 := by
    have m := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ 3*s by positivity)).mpr y
    rw [sq_abs] at m
    have a := axes.first
    unfold sq2 dot2 at a
    nlinarith
  obtain ⟨i,j⟩ := pos
  obtain ⟨c,d⟩ := unit_component axes.second
  have ss : s^2 ≤ 1/100000000 := by nlinarith
  have r : |s^2*v.1| ≤ s^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) c
  have t : |s^2*v.2| ≤ s^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) d
  have b : |u.1| ≤ 1 := (unit_component axes.first).1
  rw [abs_le] at b i j r t y
  have a : 1-3*s ≤ u.1 := by
    by_contra! w
    have g : u.1 ≤ -(1-3*s) := by
      by_contra! n
      nlinarith only [x,mul_pos (sub_pos.mpr w) (sub_pos.mpr n)]
    apply outside
    simp only [Near,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_le]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  let q := p - (8:ℝ) • u + s^2 • v + (8:ℝ) • E - s^2 • N
  have bound : q.1 ≤ 1 := by
    simp only [q,E,N,Prod.fst_add,Prod.fst_sub,Prod.smul_fst,smul_eq_mul]
    linarith
  obtain ⟨⟨A,B,h,box,k⟩⟩ := key_standard (s:=s) bound
  have e : q - (8:ℝ) • E + s^2 • N = p - (8:ℝ) • u + s^2 • v := by unfold q; abel
  exact ⟨A,B,h,box,e ▸ k⟩

theorem tether (hs : 0 < s) (sm : s ≤ 1/10000)
    (tip : Tips s p u v) (axes : Axes u v)
    (one : sq2 b = 2*s^4) (two : sq2 (p-b) = 2*s^4)
    {A B : Set V2} (apart : Split A B)
    (square : ∀ q : V2, Near (1/400) (q - ((8,-s^2) : V2)) → q ∈ interior A)
    (moving : p - (8:ℝ) • u + s^2 • v ∈ B) : Tether s p u v :=
  ⟨hs,sm,axes,tip,small_key hs sm tip axes (Slide.chain one two)
    (fun e => apart.excludes moving (square _ e)),b,one,two⟩

end VertexDecision.Universal
