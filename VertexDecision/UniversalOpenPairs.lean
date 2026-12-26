import VertexDecision.UniversalOpenFrames

noncomputable section
namespace VertexDecision.Ten.Opening
open Flare Branches Connector Filter _root_.Topology
open Narrow (signX)

variable {r L : ℝ} {m i k : ℕ} {j : Bool} {a : ℕ → Turn} {f : ℝ → ℕ → Turn}

theorem dot_ridge (v : ℝ) (x : V2) : dot2 (-v,1) x = ridge v x := by
  unfold dot2 ridge
  ring

theorem SmallPath.pinned (p : SmallPath f) (pos : 0 < r) (cap : r ≤ 1/20000) (m i : ℕ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, step r m (f t) i '' row r m i ⊆ sharp (-(slope r m i),1) := by
  let v := slope r m i
  let q := anchor r m i
  have u : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ row r m i, step r m (f t) i x ∈ sharp (-v,1) := by
    refine (row_finite _ _ _).eventually_all.mpr fun x hx => ?_
    rcases (row_exit pos cap m i).high x hx with e|e|e
    · subst x
      filter_upwards with t
      left
      ext <;> simp [step,forward,signX,Turn.act]
    · change x = q + (2/5:ℝ) • ((1,-v):V2) at e
      subst x
      filter_upwards [p.pos i] with t h
      right
      rw [dot_ridge]
      change 0 < ridge v (forward q false (f t i) _)
      convert mul_pos (show 0 < (2/5:ℝ)*(1+v^2) by positivity) h using 1
      simp [ridge,forward,signX,Turn.act]
      ring
    have g : 0 < dot2 (-v,1) (push r m zero i 1 x) := by
      rw [dot_ridge]
      exact e
    filter_upwards [(p.score r m i 1 x (-v,1)).eventually (lt_mem_nhds g)] with t h
    right
    exact h
  filter_upwards [u] with t h
  rintro _ ⟨x,hx,rfl⟩
  exact h _ hx

theorem SmallPath.adjacent (p : SmallPath f) (big : 40000 ≤ L) (j : Bool) (hi : i ≤ m+2) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, flat m L j (f t) i ∩ flat m L j (f t) (i+1) =
      {draw m L j (f t) (i+1) 0} := by
  obtain ⟨h,b⟩ := key_bounds big j
  have g := raw_entry (j:=j) big hi
  filter_upwards [p.pinned h b m i] with t u
  apply hit_shift (by omega)
  rw [live hi]
  refine single (-(slope (World.key L j) m i),1) ?_ g.1 u ?_
  · refine ⟨_,(row_exit h b m i).pin,?_⟩
    ext <;> simp [step,forward,signX,Turn.act]
  intro x hx
  rw [dot_ridge]
  exact g.2 x hx

theorem SmallPath.far (p : SmallPath f) (big : 40000 ≤ L) (j : Bool)
    (hi : i+k ≤ m+3) (hk : 3 ≤ k) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Disjoint (flat m L j (f t) i) (flat m L j (f t) (i+k)) := by
  obtain ⟨h,b⟩ := key_bounds big j
  let r := World.key L j
  have u : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ row r m i,
      dot2 (1,0) (push r m (f t) i k x) < -(11/10) := by
    refine (row_finite _ _ _).eventually_all.mpr fun x hx => ?_
    refine (p.score r m i k x (1,0)).eventually (gt_mem_nhds ?_)
    simp only [dot2,one_mul,zero_mul,add_zero]
    have g : (3:ℝ) ≤ k := by exact_mod_cast hk
    change (push (World.key L j) m zero i k x).1 < _
    linarith only [push_far h b m i k x,((row_bounds h b m i).span _ hx).2,g]
  filter_upwards [u] with t s
  apply gap_shift hi
  rw [live (by omega)]
  refine split_line (1,0) (-(11/10)) ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact s _ hx
  intro x hx
  simpa [dot2] using raw_left big m (i+k) j x hx


end VertexDecision.Ten.Opening
