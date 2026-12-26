import VertexDecision.PowerBounds

noncomputable section
namespace VertexDecision

def SmallRoot (n k : ℕ) (x : ℝ) : Prop :=
  1 ≤ k ∧ ∃ a b : ℝ, PowerSpan k (k*(n+1)) a ∧ PowerSpan k (k*(n+1)) b ∧ b ≠ 0 ∧ x = a/b

namespace SmallRoot

def prodCost (k l : ℕ) := k*l+k+l
def addCost (k l : ℕ) := let s := prodCost k l; s*s+s+s+1
def sqrtCost (k : ℕ) := prodCost k k + prodCost k k
def budget (n k : ℕ) := PowerSpan.radius k (k*(n+1)) + PowerSpan.radius k (k*(n+1))

variable {n m k l : ℕ} {x y : ℝ}

theorem mono (a : SmallRoot n k x) (p : n ≤ m) (q : k ≤ l) : SmallRoot m l x := by
  obtain ⟨t,u,v,r,s,nz,e⟩ := a
  exact ⟨t.trans q,u,v,r.mono q (Nat.mul_le_mul q (by omega)),
    s.mono q (Nat.mul_le_mul q (by omega)),nz,e⟩

theorem ofRat (a : SmallRat n x) : SmallRoot n 1 x := by
  obtain ⟨u,v,nz,l,r,e⟩ := a
  exact ⟨le_rfl,u,v,(PowerSpan.int _ l).mono le_rfl (by simp),
    (PowerSpan.int _ r).mono le_rfl (by simp),by exact_mod_cast nz,e⟩

theorem zero (p : 1 ≤ k) : SmallRoot n k 0 :=
  (ofRat (SmallRat.zero n)).mono le_rfl p

theorem one (p : 1 ≤ k) : SmallRoot n k 1 :=
  (ofRat (SmallRat.one n)).mono le_rfl p

theorem inv (a : SmallRoot n k x) : SmallRoot n k x⁻¹ := by
  obtain ⟨t,u,v,r,s,nz,rfl⟩ := a
  by_cases h : u=0
  · rw [h,zero_div,inv_zero]
    exact zero t
  exact ⟨t,v,u,s,r,h,by rw [inv_div]⟩

theorem neg (a : SmallRoot n k x) : SmallRoot n k (-x) := by
  obtain ⟨t,u,v,r,s,nz,rfl⟩ := a
  exact ⟨t,-u,v,r.neg,s,nz,by rw [neg_div]⟩

theorem abs (a : SmallRoot n k x) : SmallRoot n k |x| := by
  rcases le_total 0 x with h|h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; exact a.neg

private theorem product (a : PowerSpan k (k*(n+1)) x) (b : PowerSpan l (l*(n+1)) y) :
    PowerSpan (prodCost k l) (prodCost k l*(n+1)) (x*y) := by
  apply (a.mul b).mono (by unfold prodCost;omega)
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by unfold prodCost;omega)

theorem mul (a : SmallRoot n k x) (b : SmallRoot n l y) :
    SmallRoot n (prodCost k l) (x*y) := by
  obtain ⟨t,u,v,r,s,nz,rfl⟩ := a
  obtain ⟨t',u',v',r',s',nz',rfl⟩ := b
  exact ⟨by unfold prodCost;omega,u*u',v*v',product r r',product s s',mul_ne_zero nz nz',
    div_mul_div_comm ..⟩

theorem div (a : SmallRoot n k x) (b : SmallRoot n l y) :
    SmallRoot n (prodCost k l) (x/y) := by
  rw [div_eq_mul_inv]
  exact a.mul b.inv

theorem add (a : SmallRoot n k x) (b : SmallRoot n l y) :
    SmallRoot n (addCost k l) (x+y) := by
  obtain ⟨t,u,v,r,s,nz,rfl⟩ := a
  obtain ⟨t',u',v',r',s',nz',rfl⟩ := b
  let p := prodCost k l
  have e : prodCost k l ≤ addCost k l := by unfold addCost;dsimp;omega
  refine ⟨by unfold addCost;dsimp;omega,u*v'+v*u',v*v',?_,
    (product s s').mono e (Nat.mul_le_mul_right _ e),mul_ne_zero nz nz',?_⟩
  · apply ((product r s').add (product s r')).mono (by unfold addCost;dsimp;omega)
    rw [← add_mul]
    calc
      _ ≤ (p+p+1)*(n+1) := by rw [Nat.succ_mul]; unfold p;omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold p addCost;dsimp;omega)
  · field_simp

theorem sub (a : SmallRoot n k x) (b : SmallRoot n l y) :
    SmallRoot n (addCost k l) (x-y) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

theorem sqrt (a : SmallRoot n k x) : SmallRoot n (sqrtCost k) (Real.sqrt x) := by
  obtain ⟨t,u,v,r,s,nz,rfl⟩ := a
  have p : 1 ≤ prodCost k k := by unfold prodCost;omega
  have q : k ≤ sqrtCost k := by unfold sqrtCost prodCost;omega
  refine ⟨t.trans q,Real.sqrt (u*v),|v|,
    ((product r s).sqrt p).mono le_rfl (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),
    s.abs.mono q (Nat.mul_le_mul_right _ q),abs_ne_zero.mpr nz,?_⟩
  have e : u*v = u/v*v^2 := by field_simp
  rw [e,Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq_eq_abs,mul_div_cancel_right₀ _ (abs_ne_zero.mpr nz)]

theorem le (a : SmallRoot n k x) : |x| ≤ 2^(budget n k) := by
  obtain ⟨_,u,v,r,s,_,rfl⟩ := a
  rw [abs_div,div_eq_mul_inv,budget,pow_add]
  exact mul_le_mul r.le s.inv_le (by positivity) (by positivity)

theorem gap (a : SmallRoot n k x) (nz : x ≠ 0) : (2^(budget n k):ℝ)⁻¹ ≤ |x| := by
  have h := a.inv.le
  rw [abs_inv] at h
  simpa using one_div_le_one_div_of_le (inv_pos.mpr (abs_pos.mpr nz)) h

end SmallRoot

theorem SmallRat.toRoot {n : ℕ} {x : ℝ} (a : SmallRat n x) : SmallRoot n 1 x :=
  SmallRoot.ofRat a

end VertexDecision
