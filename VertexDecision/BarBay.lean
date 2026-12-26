import VertexDecision.HingeBay

noncomputable section
namespace VertexDecision.Trace
open Flare Lock.Plate VertexDecision.Array
open Slide (Near)

abbrev BarIndex := Bool ⊕ Bank ⊕ Bank

variable {p : Port} {F W : Bodies} {x y s h t k : ℝ} {f g : V2 → V2}

def barFace (s h t x y : ℝ) (f g : V2 → V2) : BarIndex → Set V2
  | .inl true => plank h f
  | .inl false => endCap t g
  | .inr (.inl i) => bank s 0 false i
  | .inr (.inr i) => bank s (hub x y) true i

theorem bar_clear (r : BarStation s h t k x y f g) :
    Pairwise (fun i j => Apart (barFace s h t x y f g i) (barFace s h t x y f g j)) := by
  rintro ((_ | _)|i|i) ((_ | _)|j|j) ne
  · exact (ne rfl).elim
  · exact backward r.together
  · exact backward (r.below j)
  · exact r.above j
  · exact r.together
  · exact (ne rfl).elim
  · exact r.base j
  · exact r.endAt j
  · exact r.below i
  · exact backward (r.base i)
  · exact r.first (fun e => ne (by rw [e]))
  · exact r.cross i j
  · exact backward (r.above i)
  · exact backward (r.endAt i)
  · exact backward (r.cross j i)
  · exact r.second (fun e => ne (by rw [e]))

theorem bar_bounds (pos : 0 < s) (sm : s ≤ 1/10000)
    (hp : 0 < h) (hs : h ≤ 1/10^16) (tp : 0 < t) (ts : t ≤ 1/100)
    (hx : |x| ≤ 1/10000000) (hy : |y| ≤ 1/10000) (i : BarIndex) (z : V2)
    (hz : z ∈ barFace s h t x y (footpath (hub x y)) (hat (hub x y)) i) :
    |z.1| ≤ 8 ∧ -9 ≤ z.2 ∧ z.2 ≤ 109+y := by
  have tall : 99 ≤ (hub x y).2 := by unfold hub; linarith [(abs_le.mp hy).1]
  have short : (hub x y).2 ≤ 101 := by unfold hub; linarith [(abs_le.mp hy).2]
  rcases i with (_ | _)|i|i
  · have a := hat_limits (d := hub x y) tp ts hz
    simp only [ratio,ite_true,hub,abs_le] at a hx hy ⊢
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · have a := plank_limits (d := hub x y) hp hs hx tall short hz
    have b := a.height
    simp only [hub] at b
    exact ⟨(a.width short).trans (by norm_num),by linarith,by linarith⟩
  · have a := bank_box pos sm 0 false i hz
    simp [abs_le] at a hy ⊢
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · have a := bank_box pos sm (hub x y) true i hz
    simp only [hub,abs_le] at a hx hy ⊢
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

namespace Port

def unionBar (p : Port) (F W : Bodies) (s h t : ℝ) (f g : V2 → V2) (i : BarIndex) :=
  offsetBy (p.centerAt F W+(0,-50)) (barFace s h t (p.jump F W).1 (p.jump F W).2 f g i)

theorem bar_fit (pos : 0 < s) (sm : s ≤ 1/10000) (direction : p.outward = -Lock.N)
    (hp : 0 < h) (hs : h ≤ 1/10^16) (tp : 0 < t) (ts : t ≤ 1/100)
    (hx : |(p.jump F W).1| ≤ 1/10000000) (hy : |(p.jump F W).2| ≤ 1/10000)
    (r : BarStation s h t k (p.jump F W).1 (p.jump F W).2
      (footpath (hub (p.jump F W).1 (p.jump F W).2)) (hat (hub (p.jump F W).1 (p.jump F W).2))) :
    Fits p F W .bar (p.unionBar F W s h t
      (footpath (hub (p.jump F W).1 (p.jump F W).2)) (hat (hub (p.jump F W).1 (p.jump F W).2))) := by
  refine ⟨?_,fun _ _ ne => offset_apart _ (bar_clear r ne)⟩
  intro i
  have b := bar_bounds pos sm hp hs tp ts hx hy i
  simp only [jump,abs_le,Prod.fst_sub,Prod.snd_sub] at hx hy
  constructor <;> rintro _ ⟨z,hz,rfl⟩ <;> have a := b z hz
  all_goals
    simp only [Near,jump,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,abs_le] at a ⊢
    simp [peer_outward,direction,Lock.N,dot2,RodKind.limit,RodKind.start]
    repeat' apply And.intro
    all_goals linarith

theorem assemble_bar (pos : 0 < s) (sm : s ≤ 1/10000) (direction : p.outward = -Lock.N)
    (hx : |(p.jump F W).1| ≤ 1/10000000) (hy : |(p.jump F W).2| ≤ 1/10000)
    (hk : |k| ≤ 1/1000) (test : Socket.Test (p.jump F W).1 (p.jump F W).2 k) :
    ∃ f g, BarStation s ((Lock.delta s)^2) (Lock.delta s) k (p.jump F W).1 (p.jump F W).2 f g ∧
      Fits p F W .bar (p.unionBar F W s ((Lock.delta s)^2) (Lock.delta s) f g) := by
  obtain ⟨hp,hs,tp,ts⟩ := rounding pos sm
  have r := place_station pos sm hp hs tp ts hx hy ((Socket.test_iff hx hy hk).mp test)
  exact ⟨_,_,r,bar_fit pos sm direction hp hs tp ts hx hy r⟩

end Port
end VertexDecision.Trace
