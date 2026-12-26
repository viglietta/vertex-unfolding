import VertexDecision.TargetError
import VertexDecision.RatDistinct

noncomputable section
namespace VertexDecision.Jet
open Flare Plane SmallRoot Cap Cap.Pins Cap.Plates

def fee (n k e : ℕ) :=
    n+1 + sharp n (testA k) (tax n (inc (inc k)) (e+1+1)) +
      sharp n (testB k) (tax n (inc k) (e+1)) +
      sharp n (testC k) (tax n (inc k) (e+1)+1) +
      sharp n (testD k) (budget n 1+tax n (inc k) (e+1)+1) +
      sharp n (testE k) (budget n 1+(e+1)+1)

def bits (n : ℕ) := fee (2*n+1) tipIndex (defect (2*n+1))

variable {n m k e : ℕ} {t : ℝ}

theorem bits_linear (n : ℕ) : bits n ≤ bits 0 * (n+1) := by
  suffices ∀ k : ℕ, fee (2*n+1) k (defect (2*n+1)) ≤ fee (2*0+1) k (defect (2*0+1)) * (n+1) from this _
  intro k
  unfold fee sharp tax loss budget PowerSpan.radius defect
  ring_nf
  gcongr <;> omega

theorem fee_low (n k e : ℕ) : n+1 ≤ fee n k e := by unfold fee;omega

theorem finite_step (n k e : ℕ) : Fine n k e (2^(fee n k e):ℝ)⁻¹ := by
  have i (x : ℕ) (h : x ≤ fee n k e) : (2^(fee n k e):ℝ)⁻¹ ≤ (2^x:ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  exact ⟨⟨by positivity,i _ (by unfold fee;omega)⟩,⟨by positivity,i _ (by unfold fee;omega)⟩,
    ⟨by positivity,i _ (by unfold fee;omega)⟩,⟨by positivity,i _ (by unfold fee;omega)⟩,
    ⟨by positivity,i _ (by unfold fee;omega)⟩⟩

theorem thin (y : ℝ) (p : 0 < y) (q : SmallRat n y) (m : ℕ) (s : n < m) :
    ((2^m:ℝ)⁻¹)^3 < y := by
  have g := q.gap p.ne'
  rw [abs_of_pos p] at g
  apply lt_of_lt_of_le _ g
  rw [inv_pow,← pow_mul]
  exact inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))

theorem marks {I : Type} [Fintype I] (x : I → ℝ) (h : ∀ i, Limit m (x i)) :
    ∃ a : I → ℝ, (∀ i, SmallRat (2*m+Fintype.card I+3) (a i) ∧ |a i - x i| ≤ (2^m:ℝ)⁻¹) ∧
      Function.Injective a := by
  let y i := x i + (2^m:ℝ)⁻¹
  obtain ⟨a,b,_,l⟩ := SmallRat.distinct x y (fun _ z (_ : Unit) => z) h (fun i => by simp [y])
    (fun _ _ _ _ _ _ _ => Subsingleton.elim _ _) (fun _ _ => Function.injective_id)
  have e : SmallRat.trials I Unit = Fintype.card I+2 := by simp [SmallRat.trials]
  refine ⟨a,fun i => ?_,fun i j r => congrArg Prod.fst (l (a₁ := (i,())) (a₂ := (j,())) r)⟩
  obtain ⟨s,u,v⟩ := b i
  refine ⟨s.mono (by omega),?_⟩
  rw [abs_of_pos (sub_pos.mpr u)]
  unfold y at v
  linarith

def targetCost (n m : ℕ) := 2*(3*bits n)+4*m+3

variable {U K R : Type} {A : Pins U K R} {X : A.Bottom → V2}
variable [Fintype R]

theorem targets (x : ∀ b, SmallRat2 (2*n+1) (X b)) (h : A.Drawing X) :
    let t := (2^(bits n):ℝ)⁻¹
    ∃ P : Belt R → V2, (∀ v, SmallRat2 (targetCost n (Fintype.card R)) (P v)) ∧
      Function.Injective (fun v => (P v).1) ∧ ∀ v, Near t (A.lowAt X t v) (P v) := by
  let t := (2^(bits n):ℝ)⁻¹
  let Y := A.lowAt X t
  have m : 2*n+1+1 ≤ 3*bits n := by
    have t : 2*n+1+1 ≤ bits n := fee_low _ _ _
    omega
  have s := low_lim x h (show 0 < t by unfold t;positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  obtain ⟨a,b,g⟩ := marks (fun v => (Y v).1) (fun v => ((s v).1.mono m))
  obtain ⟨c,d,_⟩ := marks (fun v => (Y v).2) (fun v => ((s v).2.mono m))
  have w : Fintype.card (Belt R) = 4*Fintype.card R := by
    simp [Belt,mul_comm]
  refine ⟨fun v => (a v,c v),fun v => ?_,g,fun v => ?_⟩
  · unfold targetCost
    rw [← w]
    exact ⟨(b v).1,(d v).1⟩
  have q : t^3 = (2^(3*bits n):ℝ)⁻¹ := by unfold t;rw [inv_pow,← pow_mul,mul_comm]
  change Near t (Y v) (a v,c v)
  unfold Near
  rw [q]
  exact ⟨(b v).2,(d v).2⟩

end VertexDecision.Jet
