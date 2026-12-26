import VertexDecision.BarFit

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

variable {s h t k x y : ℝ} {z d : V2}

theorem place_probe (pos : 0 < s) (sm : s ≤ 1/10000)
    (hp : 0 < h) (hs : h ≤ 1/10^16) (tp : 0 < t) (ts : t ≤ 1/100)
    (hx : |x| ≤ 1/10000000) (hy : |y| ≤ 1/10000) (len : x^2+(100+y)^2 = 10000+k^2) :
    Probe s h t k x y (footpath (hub x y)) (hat (hub x y)) := by
  let d := hub x y
  have tall : 99 ≤ d.2 := by unfold d hub; linarith [(abs_le.mp hy).1]
  have small : d.2 ≤ 101 := by unfold d hub; linarith [(abs_le.mp hy).2]
  have keep (z : V2) (hz : z ∈ rectangle h d) := plank_limits hp hs hx tall small hz
  have len' : sq2 d = 10000+k^2 := by simpa only [sq2,dot2,d,hub,pow_two] using len
  refine ⟨place_plank _ len',place_hat t d,?_,?_,?_,?_⟩
  · intro w
    apply cone_apart pos sm w (.inl rfl)
    intro z hz
    simpa using (keep z hz).1
  · intro w
    exact cone_apart pos sm w (.inr rfl) (fun z hz => (keep z hz).2)
  · intro i
    exact backward ((rail_below pos sm i).over
      (fun z hz => (show (-7:ℝ) ≤ 0 by norm_num).trans (keep z hz).height.1))
  · intro w
    exact cone_apart pos sm w (.inl rfl) (fun _ hz => (hat_limits tp ts hz).1)

theorem rounding (pos : 0 < s) (sm : s ≤ 1/10000) :
    0 < (delta s)^2 ∧ (delta s)^2 ≤ 1/10^16 ∧ 0 < delta s ∧ delta s ≤ 1/100 := by
  have lim : delta s ≤ 1/10^9 := by unfold delta; nlinarith
  have small := sq_le_sq' (show -(1/10^9) ≤ delta s by unfold delta; nlinarith) lim
  exact ⟨by unfold delta; positivity,by linarith,(grade_range pos sm).1,by linarith⟩

theorem probe_of_test (pos : 0 < s) (sm : s ≤ 1/10000)
    (hx : |x| ≤ 1/10000000) (hy : |y| ≤ 1/10000) (hk : |k| ≤ 1/1000)
    (test : Socket.Test x y k) :
    ∃ f g, Probe s ((delta s)^2) (delta s) k x y f g := by
  obtain ⟨hp,hs,tp,ts⟩ := rounding pos sm
  exact ⟨_,_,place_probe pos sm hp hs tp ts hx hy ((Socket.test_iff hx hy hk).mp test)⟩

theorem probe_iff (pos : 0 < s) (sm : s ≤ 1/10000)
    (hx : |x| ≤ 1/10000000) (hy : |y| ≤ 1/10000) (hk : |k| ≤ 1/1000) :
    (∃ f g, Probe s ((delta s)^2) (delta s) k x y f g) ↔ Socket.Test x y k :=
  ⟨by rintro ⟨f,g,H⟩; exact H.read,probe_of_test pos sm hx hy hk⟩

end VertexDecision.Lock.Plate
