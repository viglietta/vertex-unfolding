import VertexDecision.DyadicRays

namespace VertexDecision.Dyadic
open Flare Cap Cap.Pins Cap.Plates Jet

variable {n k m : ℕ} {x : ℚ} {e : Expr} {z : ℝ}

def shift (i : Fin k) (n m : ℕ) (x : ℚ) (e : Expr) : ℚ :=
  mark i (3*m+1) (x + tol m * e.run n (3*m+1))

theorem shift_ok (i : Fin k) (h : e.ready n) (t : z = (x:ℝ)+(2^m:ℝ)⁻¹*e.val)
    (b : |z| ≤ 2^(3*m)) :
    SmallRat (2*(3*m)+k+3) (shift i n m x e:ℝ) ∧
      |(shift i n m x e:ℝ)-z| ≤ ((2^m:ℝ)⁻¹)^3 := by
  have r : |((x + tol m * e.run n (3*m+1):ℚ):ℝ)-z| ≤ (2^(3*m+1):ℝ)⁻¹ := by
    rw [t,Rat.cast_add,Rat.cast_mul,tol_cast,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < (2^m:ℝ)⁻¹)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))).trans (Expr.accurate h _)
  obtain ⟨s,l⟩ := mark_ok i b r
  rw [inv_pow,← pow_mul,mul_comm m]
  exact ⟨s.mono (by omega),l⟩

variable {U K R : Type}

def targets (n m : ℕ) (along back twin : R → R) (p : R → ℚ × ℚ)
    (rank : Belt R → Fin k) (v : Belt R) : ℚ × ℚ :=
  let r := ray along back twin p v
  let x := p (if v.2 = 0 then v.1 else along v.1)
  (shift (rank v) n m x.1 r.1, shift (rank v) n m x.2 r.2)

def realPair (q : ℚ × ℚ) : V2 := ((q.1:ℝ),(q.2:ℝ))

variable [Fintype R] {A : Pins U K R} {X : A.Bottom → V2} {p : R → ℚ × ℚ}

noncomputable def target (A : Pins U K R) (n : ℕ) (p : R → ℚ × ℚ)
    (rank : Belt R ↪ Fin (4*Fintype.card R)) (v : Belt R) : V2 :=
  realPair (targets (2*n+1) (bits n) A.along A.along.symm A.plates.twin p rank v)

theorem targets_ok (x : ∀ b, SmallRat2 (2*n+1) (X b)) (g : A.Drawing X)
    (h : ∀ i, A.site X i = realPair (p i)) (rank : Belt R ↪ Fin (4*Fintype.card R)) :
    let t := (2^(bits n):ℝ)⁻¹
    let P := target A n p rank
    (∀ v, SmallRat2 (targetCost n (Fintype.card R)) (P v)) ∧
      Function.Injective (fun v => (P v).1) ∧ ∀ v, Near t (A.lowAt X t v) (P v) := by
  let t := (2^(bits n):ℝ)⁻¹
  let P := target A n p rank
  let Y := A.lowAt X t
  have m : 2*n+1+1 ≤ 3*bits n := by
    have t : 2*n+1+1 ≤ bits n := fee_low _ _ _
    omega
  have s := low_lim x g (show 0 < t by unfold t;positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  have pair (v : Belt R) : SmallRat2 (targetCost n (Fintype.card R)) (P v) ∧ Near t (Y v) (P v) := by
    let i := if v.2 = 0 then v.1 else A.along v.1
    have c : X (A.plates.ground v) = realPair (p i) := by
      unfold Cap.Plates.ground i
      split <;> exact h _
    have r := ray_models x h v
    obtain ⟨a,b⟩ := shift_ok (rank v) (x:=(p i).1) (m:=bits n) r.valid.1
      (z := (Y v).1) (by unfold Y lowAt;rw [c,r.first];rfl) ((s v).1.mono m)
    obtain ⟨d,e⟩ := shift_ok (rank v) (x:=(p i).2) (m:=bits n) r.valid.2
      (z := (Y v).2) (by unfold Y lowAt;rw [c,r.second];rfl) ((s v).2.mono m)
    exact ⟨⟨a,d⟩,b,e⟩
  refine ⟨fun v => (pair v).1,?_,fun v => (pair v).2⟩
  intro i j e
  apply rank.injective
  simp only [target,realPair,targets,shift] at e
  exact same_mark (Rat.cast_injective e)

end VertexDecision.Dyadic
