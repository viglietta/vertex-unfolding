import VertexDecision.UniversalOpenPairs

noncomputable section
namespace VertexDecision.Ten.Opening
open Flare Branches Connector Filter _root_.Topology
open Narrow (signX)

variable {r L : ℝ} {m i k : ℕ} {j : Bool} {a : ℕ → Turn} {f : ℝ → ℕ → Turn}

def dir (m i : ℕ) : V2 := if i = m+1 then (1,0) else (1,-1/25)
def offset (m i : ℕ) : ℝ := if i = m+1 then -1 else -(24926/25000)

theorem score_height (hi : i ≤ m) (x : V2) :
    dot2 (dir m i) x - offset m i = Narrow.height x := by
  simp [dir,offset,dot2,Narrow.height,show i ≠ m+1 by omega]
  ring

theorem peak_gap (hi : i ≤ m+1) (h : StrictSeries a m r) :
    dot2 (dir m i) (push r m a i 2 (tip m i)) < offset m i := by
  by_cases e : i = m+1
  · subst i
    have u : push r m a (m+1) 2 (tip m (m+1)) = endTip r (a (m+1)) (a (m+2)) := by
      apply Prod.ext <;> norm_num [push,step,tip,endTip,anchor,forward,changedTip,signX,Turn.act] <;> ring
    rw [u]
    simp [dir,offset,dot2]
    linarith only [h.2.2]
  rw [← sub_neg,score_height (by omega)]
  by_cases k : i = m
  · subst i
    have u : push r m a m 2 (tip m m) = penTip (a m) (a (m+1)) := by
      apply Prod.ext <;> norm_num [push,step,tip,penTip,anchor,forward,Narrow.tipCorner,signX,Turn.act] <;> ring
    rw [u]
    exact h.2.1
  have u : anchor r m i = (3,3/500) := by unfold anchor; split_ifs <;> first | rfl | omega
  have v : anchor r m (i+1) = (3,3/500) := by unfold anchor; split_ifs <;> first | rfl | omega
  have g : push r m a i 2 (tip m i) = Narrow.tip (a i) (a (i+1)) := by
    apply Prod.ext <;> norm_num [push,step,tip,e,u,v,Narrow.tip,forward,Narrow.tipCorner,signX,Turn.act] <;> ring
  rw [g]
  exact h.1 _ (by omega)

theorem base_gap (pos : 0 < r) (cap : r ≤ 1/20000) (m i : ℕ) {x : V2}
    (hx : x.1 ≤ 4 ∧ -(5/2) ≤ x.2 ∧ x.2 ≤ 1/50) :
    dot2 (dir m i) (push r m zero i 2 x) < offset m i := by
  have b := anchor_base pos cap m i
  have c := anchor_base pos cap m (i+1)
  unfold offset dir
  split <;> norm_num [push,step,zero,straight,forward,signX,Turn.act,dot2] <;>
    linarith only [hx.1,hx.2.1,b.1,b.2.2.2,c.1,c.2.2.1]

theorem raw_back (big : 40000 ≤ L) (j : Bool) (hi : i ≤ m+1) (x : V2)
    (hx : x ∈ raw m L j (i+2)) : offset m i ≤ dot2 (dir m i) x := by
  by_cases e : i = m+1
  · subst i
    rw [raw,ite_eq_left rfl] at hx
    simpa [dot2,dir,offset] using (end_corner (design big).1 j).2 x hx
  obtain ⟨h,b⟩ := key_bounds big j
  rw [live (by omega)] at hx
  rw [← sub_nonneg,score_height (by omega)]
  exact (row_bounds h b m (i+2)).back _ hx

theorem SmallPath.second (p : SmallPath f) (big : 40000 ≤ L) (j : Bool)
    (hi : i ≤ m+1) (series : ∀ᶠ t : ℝ in 𝓝[>] 0, StrictSeries (f t) m (World.key L j)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Disjoint (flat m L j (f t) i) (flat m L j (f t) (i+2)) := by
  obtain ⟨h,b⟩ := key_bounds big j
  let r := World.key L j
  have u : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ row r m i,
      dot2 (dir m i) (push r m (f t) i 2 x) < offset m i := by
    refine (row_finite _ _ _).eventually_all.mpr fun x hx => ?_
    rcases row_peak h b hi x hx with e|e
    · subst x
      exact series.mono fun _ s => peak_gap hi s
    exact (p.score r m i 2 x (dir m i)).eventually (gt_mem_nhds (base_gap h b m i e))
  filter_upwards [u] with t s
  apply gap_shift (by omega)
  rw [live (by omega)]
  refine split_line (dir m i) (offset m i) ?_ (raw_back big j hi)
  rintro _ ⟨x,hx,rfl⟩
  exact s _ hx

end VertexDecision.Ten.Opening
