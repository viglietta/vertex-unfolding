import VertexDecision.PairAgree

noncomputable section
namespace VertexDecision.Sampling
open Filter Topology

def Gap (N : ℕ) (b x : ℝ) := 0 < x ∧ x ≤ 1 ∧ x * 2^(N+1) ≤ b

def Strong (N : ℕ) {I : Type} (cost : I → ℕ) (f g : I → ℝ) (a b : ℝ) : Prop :=
  (∀ i, cost i ≤ N → a ≤ f i ∧ f i ≤ 1 ∧ b ≤ g i ∧ g i ≤ 1) ∧
  ∀ i j, cost i ≤ N → cost j ≤ N → i ≠ j →
    (f i*2^(N+1) ≤ f j ∧ g i*2^(N+1) ≤ g j) ∨
    (f j*2^(N+1) ≤ f i ∧ g j*2^(N+1) ≤ g i)

variable {I : Type} {N : ℕ} {a b x y : ℝ} {cost : I → ℕ} {f g : I → ℝ}

theorem Gap.less (h : Gap N a x) {i j : ℕ} (u : i < j) {s t : ℝ}
    (p : s ≤ 1) (q : a ≤ t) :
    x^j*s*2^(N+1) ≤ x^i*t := by
  have z := h.1.le
  have k := pow_le_pow_of_le_one z h.2.1 (show i+1 ≤ j from u)
  calc
    _ ≤ x^(i+1)*2^(N+1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (mul_le_of_le_one_right (pow_nonneg z _) p).trans k
    _ ≤ _ := by
      rw [pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.2.2.trans q) (pow_nonneg z _)

theorem Strong.base (h : Gap N 1 x) (k : Gap N 1 y) :
    Strong N id (fun i => x^i) (fun i => y^i) (x^N) (y^N) := by
  have one : ∀ t : ℝ, Gap N 1 t → ∀ i : ℕ, i ≤ N → t^N ≤ t^i ∧ t^i ≤ 1 :=
    fun _ w i e => ⟨pow_le_pow_of_le_one w.1.le w.2.1 e,pow_le_one₀ w.1.le w.2.1⟩
  refine ⟨fun i e => ⟨(one x h i e).1,(one x h i e).2,one y k i e⟩,?_⟩
  intro i j _ _ ne
  rcases ne.lt_or_gt with u|u
  · right
    simpa only [mul_one] using And.intro (h.less u le_rfl le_rfl) (k.less u le_rfl le_rfl)
  · left
    simpa only [mul_one] using And.intro (h.less u le_rfl le_rfl) (k.less u le_rfl le_rfl)

theorem Strong.extend (m : Strong N cost f g a b) (h : Gap N a x) (k : Gap N b y) :
    Strong N (fun ij : ℕ × I => ij.1+cost ij.2)
      (fun ij => x^ij.1*f ij.2) (fun ij => y^ij.1*g ij.2) (x^N*a) (y^N*b) := by
  have bounds {t c s : ℝ} (w : Gap N c t) (i : ℕ) (e : i ≤ N) (l : c ≤ s) (r : s ≤ 1) :
      t^N*c ≤ t^i*s ∧ t^i*s ≤ 1 := by
    have tp := w.1
    have cp : 0 ≤ c := le_trans (by positivity) w.2.2
    exact ⟨mul_le_mul (pow_le_pow_of_le_one tp.le w.2.1 e) l cp (by positivity),
      (mul_le_of_le_one_right (pow_nonneg tp.le _) r).trans (pow_le_one₀ tp.le w.2.1)⟩
  constructor
  · rintro ⟨i,v⟩ e
    change i+cost v ≤ N at e
    obtain ⟨p,q,r,s⟩ := m.1 v (by omega)
    exact ⟨(bounds h i (by omega) p q).1,(bounds h i (by omega) p q).2,
      bounds k i (by omega) r s⟩
  rintro ⟨i,v⟩ ⟨j,w⟩ e l ne
  change i+cost v ≤ N at e
  change j+cost w ≤ N at l
  obtain ⟨p,q,r,s⟩ := m.1 v (by omega)
  obtain ⟨t,u,d,o⟩ := m.1 w (by omega)
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact Or.inr ⟨h.less lt u p,k.less lt o r⟩
  · have diff : v ≠ w := fun a => ne (by rw [a])
    simp only [mul_assoc]
    rcases m.2 v w (by omega) (by omega) diff with a|a
    · exact Or.inl ⟨mul_le_mul_of_nonneg_left a.1 (pow_nonneg h.1.le _),
        mul_le_mul_of_nonneg_left a.2 (pow_nonneg k.1.le _)⟩
    · exact Or.inr ⟨mul_le_mul_of_nonneg_left a.1 (pow_nonneg h.1.le _),
        mul_le_mul_of_nonneg_left a.2 (pow_nonneg k.1.le _)⟩
  · exact Or.inl ⟨h.less gt q t,k.less gt s d⟩

end VertexDecision.Sampling
