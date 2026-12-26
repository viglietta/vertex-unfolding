import VertexDecision.SamplingLayers

noncomputable section
namespace VertexDecision.Sampling
open Filter Topology

def tick (N i : ℕ) := ((2:ℝ)^((N+1)^(i+1)))⁻¹

theorem tick_pos (N i : ℕ) : 0 < tick N i := by unfold tick; positivity
theorem tick_le (N i : ℕ) : tick N i ≤ 1 := by
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem tick_bits {i : ℕ} (N : ℕ) (hi : i ≤ 4) :
    SmallRat ((N+1)^5) (tick N i) := by
  exact ((SmallRat.two.pow ((N+1)^(i+1))).inv).mono (by
    rw [one_mul]
    exact pow_le_pow_right₀ (by omega) (by omega))

theorem tick_eq (N i : ℕ) : tick N (i+1) = tick N i ^ (N+1) := by
  unfold tick
  rw [pow_succ (N+1) (i+1), pow_mul, inv_pow]

theorem tick_gap (N : ℕ) {i : ℕ} {b : ℝ} (h : tick N i * 2^(N+1) = b) :
    Gap N b (tick N i) ∧ tick N (i+1) * 2^(N+1) = tick N i^N * b := by
  refine ⟨⟨tick_pos ..,tick_le ..,h.le⟩,?_⟩
  rw [tick_eq,pow_succ,← h,mul_assoc]

theorem clock (N : ℕ) : Layer N (tick N 0) (tick N 1) (tick N 2) (tick N 3) (tick N 4) := by
  obtain ⟨h,a⟩ := tick_gap N (i:=0) (b:=1) (by simp [tick])
  rw [mul_one] at a
  obtain ⟨v,b⟩ := tick_gap N a
  obtain ⟨l,c⟩ := tick_gap N b
  obtain ⟨d,e⟩ := tick_gap N c
  exact ⟨h,v,l,d,(tick_gap N e).1⟩

theorem replace (N : ℕ) {P : ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (a : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ v : ℝ in 𝓝[>] 0, ∀ᶠ l : ℝ in 𝓝[>] 0,
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0, P h v l d r) :
    ∃ h v l d r, ∃ s : Seeds, P h v l d r ∧ Agrees s N ∧ Twin s 1 h (tick N 0) ∧
      Twin s 1 v (tick N 1) ∧ Twin s 1 l (tick N 2) ∧ Twin s 1 d (tick N 3) ∧
      Twin s 1 r (tick N 4) := by
  obtain ⟨h,b,e⟩ := (a.and (layers N)).exists
  obtain ⟨v,c,f⟩ := (b.and e).exists
  obtain ⟨l,d,u⟩ := (c.and f).exists
  obtain ⟨j,z,t⟩ := (d.and u).exists
  obtain ⟨r,p,k⟩ := (z.and t).exists
  refine ⟨h,v,l,j,r,_,p,k.agree (clock N),.var ?_,.var ?_,.var ?_,.var ?_,.var ?_⟩
  all_goals simp [connect]

end VertexDecision.Sampling
