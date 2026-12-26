import VertexDecision.Product

noncomputable section
namespace VertexDecision.Restrict
open VertexDecision.Array RealSystem

variable {V W : Type} {X : W → ℝ} {c k r : W} {v : Aux → W}
  {u : V → W} {w : V → ℝ} {ρ : ℝ} {g : Gate V}

def encode (c k r : W) (u : V → W) (v : Aux → W) : Gate V → List (Equation W)
  | .one i => [.add (u i) c (v none),.add r c (v none)]
  | .add i j t => [.add (u i) (u j) (v none),.add (u t) c (v none)]
  | .mul i j t => product c k (u i) (u j) r (u t) v

def values (ρ : ℝ) (w : V → ℝ) : Gate V → Aux → ℝ
  | .one _ => fun _ => Center ρ + Center 0
  | .add i j _ => fun _ => Center (ρ*w i) + Center (ρ*w j)
  | .mul i j t => productValues (ρ*w i) (ρ*w j) ρ (ρ*w t)

theorem values_good (small : Small ρ) (ok : ∀ i, Small (ρ*w i)) (n : Aux) :
    Good (values ρ w g n) := by
  cases g with
  | one i => exact small.total (by norm_num [Small] : Small 0)
  | add i j t => exact (ok i).total (ok j)
  | mul i j t => exact productValues_good (ok i) (ok j) small (ok t) n

theorem encode_holds (small : Small ρ) (ok : ∀ i, Small (ρ*w i))
    (hc : X c = 3/4) (hk : X k = 3/2) (hr : X r = Center ρ)
    (hu : ∀ i, X (u i) = Center (ρ*w i)) (hv : ∀ n, X (v n) = values ρ w g n)
    (sat : g.holds w) : Runs X (encode c k r u v g) := by
  cases g with
  | one i =>
    change w i = 1 at sat
    simp [encode,Equation.holds,hu,hv,hc,hr,values,sat,Center]
  | add i j t =>
    change w i + w j = w t at sat
    simp [encode,Equation.holds,hu,hv,hc,values,←sat,Center]
    ring
  | mul i j t =>
    change w i * w j = w t at sat
    exact run_product (ok i) (ok j) small (ok t) hc hk (hu i) (hu j) hr (hu t) hv
      (by rw [←sat]; ring)

theorem decode_holds (pos : 0 < ρ)
    (hc : X c = 3/4) (hk : X k = 3/2) (hr : X r = Center ρ)
    (hu : ∀ i, X (u i) = Center (ρ*w i))
    (sat : Runs X (encode c k r u v g)) : g.holds w := by
  cases g with
  | one i =>
    change w i = 1
    simp only [encode,cons,empty,and_true,Equation.holds,hu,hc,hr,Center] at sat
    apply mul_left_cancel₀ pos.ne'
    linarith
  | add i j t =>
    change w i + w j = w t
    simp only [encode,cons,empty,and_true,Equation.holds,hu,hc,Center] at sat
    apply mul_left_cancel₀ pos.ne'
    linarith
  | mul i j t =>
    change w i * w j = w t
    have h := product_sound hc hk sat
    rw [hu,hu,hu,hr] at h
    unfold Center at h
    apply mul_left_cancel₀ (pow_ne_zero 2 pos.ne')
    linarith

theorem encode_length (c k r : W) (u : V → W) (v : Aux → W) (g : Gate V) :
    (encode c k r u v g).length ≤ 60 := by
  cases g <;> simp [encode,product,pair,square]

abbrev Tick := Bool ⊕ SqAux

def step (c k r t : W) (a : Tick → W) :=
  [.add r r (a (.inl false)),.add (a (.inl true)) c (a (.inl false))] ++
    square c k (a (.inl true)) t (fun j => a (.inr j))

def bound (n : ℕ) := (2:ℝ)^(2^n)
def rate (n : ℕ) := 1/(4*bound n)

theorem bound_pos (n : ℕ) : 0 < bound n := by unfold bound; positivity
theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate bound; positivity

theorem rate_zero : rate 0 = 1/8 := by norm_num [rate,bound]
theorem rate_next (n : ℕ) : rate (n+1) = (2*rate n)^2 := by
  have pow : bound (n+1) = (bound n)^2 := by unfold bound; rw [pow_succ (2:ℕ),pow_mul]
  have p := bound_pos n
  unfold rate
  rw [pow]
  field_simp
  ring

theorem rate_small (n : ℕ) : rate n ≤ 1/8 := by
  induction n with
  | zero => exact rate_zero.le
  | succ n ih => rw [rate_next]; nlinarith [rate_pos n]

theorem small_rate (n : ℕ) : Small (rate n) := by
  unfold Small
  rw [abs_of_pos (rate_pos n)]
  linarith [rate_small n]

theorem twice_small (n : ℕ) : Small (2*rate n) := by
  unfold Small
  rw [abs_of_pos (mul_pos (by norm_num) (rate_pos n))]
  linarith [rate_small n]

theorem small_iff (n : ℕ) (x : ℝ) : Small (rate n*x) ↔ |x| ≤ bound n := by
  have p := bound_pos n
  unfold Small
  rw [abs_mul,abs_of_pos (rate_pos n),rate,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  ring_nf

def stepValues (n : ℕ) : Tick → ℝ
  | .inl false => Center (rate n)+Center (rate n)
  | .inl true => Center (2*rate n)
  | .inr j => sqValues (2*rate n) j

theorem step_good (n : ℕ) : ∀ j, Good (stepValues n j)
  | .inl false => (small_rate n).total (small_rate n)
  | .inl true => (twice_small n).good
  | .inr j => sqValues_good (twice_small n) j

variable {a : Tick → W} {n : ℕ} {t : W}

theorem run_step (hc : X c = 3/4) (hk : X k = 3/2)
    (hr : X r = Center (rate n)) (ht : X t = Center (rate (n+1)))
    (ha : ∀ j, X (a j) = stepValues n j) : Runs X (step c k r t a) := by
  unfold step
  rw [append]
  rw [rate_next] at ht
  refine ⟨?_,run_square (twice_small n) hc hk (ha _) ht (fun j => ha _)⟩
  simp [Equation.holds,hc,hr,ha,stepValues,Center]
  ring

theorem step_sound (hc : X c = 3/4) (hk : X k = 3/2)
    (hr : X r = Center (rate n)) (sat : Runs X (step c k r t a)) :
    X t = Center (rate (n+1)) := by
  unfold step at sat
  rw [append] at sat
  obtain ⟨p,q⟩ := sat
  simp only [cons,empty,and_true,Equation.holds,hc,hr,Center] at p
  have eq : X (a (.inl true)) - 3/4 = 2*rate n := by linarith
  rw [square_sound hc hk q,eq,rate_next]

end VertexDecision.Restrict
