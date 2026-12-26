import VertexDecision.Circuit

namespace VertexDecision.RealSystem
open ETR
namespace Circuit

variable {A : Type} {x : A → ℝ} {y : ℝ}

def number (n : ℕ) : Circuit A :=
  if h : n = 0 then zero
  else
    let a : Circuit A := number (n/2)
    let b := a.unary .add
    if n%2 = 0 then b else b.binary one .add
termination_by n
decreasing_by omega

@[simp] theorem number_run (n : ℕ) : (number n).Run x y ↔ (n:ℝ) = y := by
  induction n using Nat.strong_induction_on generalizing y with
  | ind n ih =>
    rw [number]
    split
    · subst n; simp
    · have prev := fun y : ℝ => ih (n/2) (by omega) (y := y)
      split
      · have e : (n:ℝ) = ((n/2:ℕ):ℝ) + (n/2:ℕ) := by exact_mod_cast (by omega : n = n/2+n/2)
        simp only [unary_run,prev,Op.eval]
        simp [← e]
      · have e : (n:ℝ) = ((n/2:ℕ):ℝ) + (n/2:ℕ) + 1 := by
          exact_mod_cast (by omega : n = n/2+n/2+1)
        simp only [binary_run,unary_run,prev,Op.eval,one_run]
        simp [← e]

def integer : ℤ → Circuit A
  | .ofNat n => number n
  | .negSucc n => zero.binary (number (n+1)) .sub

@[simp] theorem integer_run (n : ℤ) : (integer n).Run x y ↔ (n:ℝ) = y := by
  cases n <;> simp [integer,binary_run,Op.eval]

def term : Term A → Circuit A
  | .var i => var i
  | .int i => integer i
  | .sub a b => (term a).binary (term b) .sub
  | .add a b => (term a).binary (term b) .add
  | .mul a b => (term a).binary (term b) .mul

@[simp] theorem term_run (t : Term A) : (term t).Run x y ↔ t.eval x = y := by
  induction t generalizing y <;> simp [*,term,Term.eval,binary_run,Op.eval]

def test : Formula A → Circuit A
  | .const t => if t then zero else one
  | .eq a b => (term a).binary (term b) .sub
  | .le a b => ((term a).binary (choose.unary .mul) .add).binary (term b) .sub
  | .lt a b => (((term b).binary (term a) .sub).binary (choose.unary .mul) .mul).binary one .sub
  | .and a b => ((test a).unary .mul).binary ((test b).unary .mul) .add
  | .or a b => (test a).binary (test b) .mul

theorem exists_run (x : A → ℝ) (t : Formula A) : ∃ y, (test t).Run x y := by
  induction t with
  | const b => cases b <;> simp [test]
  | eq a b => exact ⟨_,(binary_run _ _ _).mpr ⟨_,_,(term_run _).mpr rfl,(term_run _).mpr rfl,rfl⟩⟩
  | le a b =>
    have u : (choose.unary .mul).Run x 0 :=
      (unary_run _ _).mpr ⟨0,choose_run,zero_mul _⟩
    exact ⟨_,(binary_run _ _ _).mpr ⟨_,_,(binary_run _ _ _).mpr
      ⟨_,_,(term_run _).mpr rfl,u,rfl⟩,(term_run _).mpr rfl,rfl⟩⟩
  | lt a b =>
    have u : (choose.unary .mul).Run x 0 :=
      (unary_run _ _).mpr ⟨0,choose_run,zero_mul _⟩
    exact ⟨_,(binary_run _ _ _).mpr ⟨_,_,(binary_run _ _ _).mpr
      ⟨_,_,(binary_run _ _ _).mpr ⟨_,_,(term_run _).mpr rfl,(term_run _).mpr rfl,rfl⟩,
      u,rfl⟩,one_run.mpr rfl,rfl⟩⟩
  | and a b ia ib =>
    obtain ⟨u,hu⟩ := ia
    obtain ⟨v,hv⟩ := ib
    exact ⟨_,(binary_run _ _ _).mpr ⟨_,_,(unary_run _ _).mpr ⟨_,hu,rfl⟩,
      (unary_run _ _).mpr ⟨_,hv,rfl⟩,rfl⟩⟩
  | or a b ia ib =>
    obtain ⟨u,hu⟩ := ia
    obtain ⟨v,hv⟩ := ib
    exact ⟨_,(binary_run _ _ _).mpr ⟨_,_,hu,hv,rfl⟩⟩

theorem test_run (t : Formula A) : (test t).Run x 0 ↔ t.eval x := by
  induction t with
  | const b => cases b <;> simp [test,Formula.eval]
  | eq a b => simp [test,Formula.eval,binary_run,Op.eval,sub_eq_zero]
  | le a b =>
    simp [test,Formula.eval,binary_run,unary_run,Op.eval,sub_eq_zero]
    constructor
    · rintro ⟨z,eq⟩; nlinarith
    · intro le
      refine ⟨Real.sqrt (b.eval x-a.eval x),?_⟩
      nlinarith [Real.sq_sqrt (sub_nonneg.mpr le)]
  | lt a b =>
    simp [test,Formula.eval,binary_run,unary_run,Op.eval,sub_eq_zero]
    constructor
    · rintro ⟨z,eq⟩
      by_contra! ne
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ne) (sq_nonneg z)]
    · intro lt
      have p := sub_pos.mpr lt
      refine ⟨Real.sqrt ((b.eval x-a.eval x)⁻¹),?_⟩
      rw [← sq,Real.sq_sqrt (inv_nonneg.mpr p.le),mul_inv_cancel₀ p.ne']
  | and a b ia ib =>
    simp only [test,Formula.eval,binary_run,unary_run,Op.eval,← ia,← ib]
    constructor
    · rintro ⟨_,_,⟨u,h,rfl⟩,⟨v,k,rfl⟩,z⟩
      have a0 : u = 0 := by nlinarith [sq_nonneg v]
      have b0 : v = 0 := by nlinarith [sq_nonneg u]
      exact ⟨a0 ▸ h,b0 ▸ k⟩
    · rintro ⟨h,k⟩
      exact ⟨_,_,⟨_,h,rfl⟩,⟨_,k,rfl⟩,by norm_num⟩
  | or a b ia ib =>
    simp only [test,Formula.eval,binary_run,Op.eval,← ia,← ib]
    constructor
    · rintro ⟨u,v,h,k,z⟩
      rcases mul_eq_zero.mp z with rfl|rfl
      · exact .inl h
      · exact .inr k
    · rintro (h|k)
      · obtain ⟨v,w⟩ := exists_run x b
        exact ⟨_,_,h,w,zero_mul _⟩
      · obtain ⟨u,w⟩ := exists_run x a
        exact ⟨_,_,w,k,mul_zero _⟩

theorem reduce (t : Formula A) : (∃ x, t.eval x) ↔ ∃ w, Solves (test t).system w := by
  simp only [system_iff,test_run]

end Circuit
end VertexDecision.RealSystem
