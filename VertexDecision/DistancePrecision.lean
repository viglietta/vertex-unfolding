import VertexDecision.DistanceJoint
import VertexDecision.DistanceFormula

noncomputable section
namespace VertexDecision.RealSystem.Distance
open ETR Circuit

variable {A : Type} [Fintype A] {x : A → ℝ} {l b h : ℕ}

def precision (n s l b r : ℕ) :=
  17 + (15*(n+s*(6*l+12)+1)+r+8*((b+l+1)*(s+1)))

theorem precision_mono {n s t l b r : ℕ} (le : s ≤ t) :
    precision n s l b r ≤ precision n t l b r := by
  unfold precision
  have := Nat.mul_le_mul_right (6*l+12) le
  have := Nat.mul_le_mul_left (b+l+1) (Nat.add_le_add_right le 1)
  omega

theorem exact_from_joint (t : Formula A) (basic : Basic t) (ok : bits l t) (yes : t.eval x)
    (bound : Bounded x (2^b)) (xs : List (A × A))
    (size : precision (Fintype.card A) t.size l b xs.length ≤ h)
    (near : ∀ i ∈ xs, |x i.1 - x i.2| ≤ accuracy h) :
    ∃ y, t.eval y ∧ ∀ i ∈ xs, y i.1 = y i.2 := by
  let c := test t
  let k := (b+l+1)*(t.size+1)
  obtain ⟨_,w,g,z,r⟩ := limited_test t basic ok yes bound
  let a := Sum.elim x w
  have sol : Solves c.system a := by
    unfold Solves system
    rw [List.forall_mem_cons]
    exact ⟨by change a c.out + a c.out = a c.out; change a c.out = 0 at z; rw [z,zero_add],g⟩
  have sqb (i : A ⊕ c.Var) : (a i)^2 ≤ 2^(2*k) := by
    have u : |a i| ≤ (2:ℝ)^k := by
      cases i with
      | inl j => exact (bound j).trans inputs_le
      | inr j => exact (r j).trans (ceiling_le (Nat.le_succ _))
    rw [Nat.mul_comm 2 k,pow_mul]
    have s := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ (2:ℝ)^k by positivity)).mpr u
    rwa [sq_abs] at s
  let pair (i : A × A) : Gate (A ⊕ c.Var) := .add (.inl i.1) c.out (.inl i.2)
  let js := xs.map pair
  have jsmall (i) (hi : i ∈ js) : |residual i a| ≤ accuracy h := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    change |x u.1 + a c.out - x u.2| ≤ _
    change a c.out = 0 at z
    rw [z,add_zero]
    exact near u hu
  have fit : stages (Fintype.card (A ⊕ c.Var)) (c.system.length + js.length) (2*k) ≤ h := by
    have cost := (Circuit.compile t ok).1
    unfold stages js k c
    rw [List.length_map]
    unfold precision at size
    omega
  obtain ⟨y,val,f,_⟩ := restore js fit sqb sol jsmall
  have v : y c.out + y c.out = y c.out := val _ List.mem_cons_self
  have out : y c.out = 0 := add_left_cancel (v.trans (add_zero _).symm)
  refine ⟨y ∘ Sum.inl,(test_run t).mp ?_,?_⟩
  case refine_2 =>
    intro i hi
    have e : y (.inl i.1)+y c.out = y (.inl i.2) :=
      f (pair i) (List.mem_map.mpr ⟨i,hi,rfl⟩)
    rw [out,add_zero] at e
    exact e
  have idy : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by funext i; cases i <;> rfl
  refine ⟨y ∘ Sum.inr,?_,?_⟩
  · rw [idy]; exact fun _ e => val _ (List.mem_cons_of_mem _ e)
  · rw [idy]; exact out

theorem exact_from_weak (t : Formula A) (weak : Weak t) (ok : bits l t) (yes : t.eval x)
    (bound : Bounded x (2^b)) (xs : List (A × A))
    (size : precision (Fintype.card A) t.size l b xs.length ≤ h)
    (near : ∀ i ∈ xs, |x i.1 - x i.2| ≤ accuracy h) :
    ∃ y, t.eval y ∧ ∀ i ∈ xs, y i.1 = y i.2 := by
  obtain ⟨u,g,e,f,w,j⟩ := true_branch t weak ok yes
  obtain ⟨y,val,r⟩ := exact_from_joint u g e w bound xs ((precision_mono f).trans size) near
  exact ⟨y,j y val,r⟩

end VertexDecision.RealSystem.Distance
