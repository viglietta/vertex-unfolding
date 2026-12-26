import VertexDecision.DiskMount

noncomputable section
namespace VertexDecision.DiskSection
open Flare Filter Separation _root_.Topology

namespace RimLimit
abbrev Tri := Fin 3 → V3

def gradient (u : Tri) : V2 :=
  let b := u 1-u 0
  let c := u 2-u 0
  let d := orient (u 0) (u 1) (u 2)
  ((b.2.2*c.2.1-b.2.1*c.2.2)/d,(b.1*c.2.2-b.2.2*c.1)/d)

variable {M q H : ℝ} {u : Tri}

theorem rises (a : orient (u 0) (u 1) (u 2) ≠ 0) (i j : Fin 3) :
    (u j).2.2-(u i).2.2 = (gradient u).1*((u j).1-(u i).1)+
      (gradient u).2*((u j).2.1-(u i).2.1) := by
  have e (k : Fin 3) : (u k).2.2-(u 0).2.2 = (gradient u).1*((u k).1-(u 0).1)+
      (gradient u).2*((u k).2.1-(u 0).2.1) := by
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k with rfl|rfl|rfl
    · simp
    all_goals
      simp only [gradient,Prod.fst_sub,Prod.snd_sub]
      field_simp
      unfold orient
      ring
  linarith [e i,e j]

theorem gradient_zero (z : ∀ i, (u i).2.2 = H) : gradient u = 0 := by
  simp [gradient,z]

structure Slender (M q : ℝ) (u : Tri) : Prop where
  area : orient (u 0) (u 1) (u 2) ≠ 0
  narrow : ∀ i j, i ≠ j → 100*M*q*|(u j).2.1-(u i).2.1| < |(u j).1-(u i).1|

theorem Slender.ready {J : Type} {μ : Filter J} (a : Slender M q u) (m : 0 < M) (p : 0 < q)
    (z : ∀ i, (u i).2.2 = H) (v : J → Tri)
    (t : ∀ i, Tendsto (fun x => v x i) μ (𝓝 (u i))) :
    ∀ᶠ x in μ, Ready M q (v x) (gradient (v x)) := by
  have ar : Tendsto (fun x => orient (v x 0) (v x 1) (v x 2)) μ
      (𝓝 (orient (u 0) (u 1) (u 2))) := by
    unfold orient
    exact (((t 1).fst_nhds.sub (t 0).fst_nhds).mul
      ((t 2).snd_nhds.fst_nhds.sub (t 0).snd_nhds.fst_nhds)).sub
      (((t 1).snd_nhds.fst_nhds.sub (t 0).snd_nhds.fst_nhds).mul ((t 2).fst_nhds.sub (t 0).fst_nhds))
  have g : Tendsto (fun x => gradient (v x)) μ (𝓝 (gradient u)) := by
    have b := (t 1).sub (t 0)
    have c := (t 2).sub (t 0)
    exact Tendsto.prodMk_nhds
      ((((b.snd_nhds.snd_nhds.mul c.snd_nhds.fst_nhds).sub
        (b.snd_nhds.fst_nhds.mul c.snd_nhds.snd_nhds))).div ar a.area)
      (((b.fst_nhds.mul c.snd_nhds.snd_nhds).sub
        (b.snd_nhds.snd_nhds.mul c.fst_nhds)).div ar a.area)
  rw [gradient_zero z] at g
  have narrow : ∀ᶠ x in μ, ∀ i j, i ≠ j →
      100*M*q*|(v x j).2.1-(v x i).2.1| < |(v x j).1-(v x i).1| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ l => (l e).elim
    have b := ((t j).snd_nhds.fst_nhds.sub (t i).snd_nhds.fst_nhds).abs.const_mul (100*M*q)
    have c := ((t j).fst_nhds.sub (t i).fst_nhds).abs
    exact (b.eventually_lt c (a.narrow i j e)).mono fun _ f _ => f
  filter_upwards [narrow,ar.eventually_ne a.area,
    (g.fst_nhds.abs.const_mul (1000*M*q)).eventually (gt_mem_nhds (by simp : 1000*M*q*|(0:V2).1| < 1)),
    (g.snd_nhds.abs.const_mul (1000*M*q)).eventually (gt_mem_nhds (by simp : 1000*M*q*|(0:V2).2| < 1))]
    with x small ne l k
  refine ⟨?_,ne,?_,rises ne,le_of_lt l,le_of_lt k⟩
  · intro i j eq
    by_contra h
    have r := small i j h
    change (v x i).1 = (v x j).1 at eq
    rw [eq,sub_self,abs_zero] at r
    exact (not_lt.mpr (by positivity)) r
  · intro i j
    by_cases e : i = j
    · simp [e]
    exact (small i j e).le

end RimLimit
end VertexDecision.DiskSection
