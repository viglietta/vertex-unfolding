import Bloom.LogicRead

namespace Bloom.Logic
variable {m : Nat} {A : Type} {t : Test m A}

def Gap (u d : Int) := 0 < d ∧ (d ≤ 8*u ∨ 8*u ≤ -d)

theorem Gap.test {u d : Int} (g : Gap u d) {p q : Int}
    (pos : 0 < q) (small : -q ≤ 100*p ∧ 100*p ≤ q) :
    0 ≤ u*q + p*d ↔ 0 ≤ u := by
  obtain ⟨h,a⟩ := g
  have z := Int.mul_pos pos h
  have x := Int.mul_le_mul_of_nonneg_right small.1 (Int.le_of_lt h)
  have y := Int.mul_le_mul_of_nonneg_right small.2 (Int.le_of_lt h)
  rcases a with a|a
  · have t := Int.mul_le_mul_of_nonneg_right a (Int.le_of_lt pos)
    grind
  · have t := Int.mul_le_mul_of_nonneg_right a (Int.le_of_lt pos)
    grind

theorem Gap.blend {u v d : Int} (a : Gap u d) (b : Gap v d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) {p q : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) (pos : 0 < p+q) :
    Gap (u*p+v*q) (d*(p+q)) ∧ 0 ≤ u*p+v*q := by
  have x : d ≤ 8*u := by unfold Gap at a; omega
  have y : d ≤ 8*v := by unfold Gap at b; omega
  have l := Int.mul_le_mul_of_nonneg_right x hp
  have r := Int.mul_le_mul_of_nonneg_right y hq
  refine ⟨⟨Int.mul_pos a.1 pos, .inl ?_⟩,Int.add_nonneg (Int.mul_nonneg hu hp) (Int.mul_nonneg hv hq)⟩
  rw [Int.mul_add,Int.mul_add,←Int.mul_assoc,←Int.mul_assoc 8]
  exact Int.add_le_add l r

theorem binary_margins (h : Bounds t) (b : State m A) :
    Gap (low t b-Lm t) 8 ∧ Gap (low t b-Le t) 8 ∧
    Gap (Um t-high t b) 8 ∧ Gap (Ue t-high t b) 8 ∧ Gap (J t b) (20*H t) := by
  have j := (middle h b).2
  have m : 980*(H t*M t) ≥ 2500*H t := by
    have l := big h
    have k := Int.mul_le_mul_of_nonneg_left (show 3 ≤ M t by omega) (Int.le_of_lt (H_pos t))
    have := H_pos t
    rw [Int.mul_comm _ 3] at k
    omega
  have := H_pos t
  refine ⟨?_,?_,?_,?_,by unfold Gap; omega⟩
  all_goals simp only [Gap,low,high,Lm,Le,Um,Ue] <;> omega

theorem U_range (h : Bounds t) (b : State m A) (a : Ordinary t b) :
    -121*(8*M t) ≤ 100*high t b ∧ 100*high t b ≤ 8*M t := by
  have k := ell_le t b
  have s := bit_range (b.Y (t.second,true))
  have l := big h
  rw [ordinary_iff h,Row] at a
  unfold high
  cases z : b.z <;> simp only [z,Bool.false_eq_true,ite_false,ite_true] at a
  all_goals
    rcases a with ⟨x,y,_⟩|⟨x,y⟩
    all_goals simp [x,y,bit] at s ⊢; unfold M at *; omega

end Bloom.Logic
