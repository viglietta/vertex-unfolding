import VertexDecision.FrameSingle
import Mathlib.GroupTheory.Perm.Basic

namespace VertexDecision.SectorOrder

def EitherWay {A : Type} (x y a b : A) := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def ClearPairs {X K : Type} (key : X → K) (L R : X → ℕ) :=
  ∀ i j, key i = key j → ∀ a b c d, a < b → b < c → c < d →
    EitherWay (L i) (R i) a c → EitherWay (L j) (R j) b d → False

def charge (n a b : ℕ) : ℤ :=
  let t := |(b:ℤ)-a|
  t*((n:ℤ)-t)

theorem symmetric_charge (n i j : ℕ) : charge n i j = charge n j i := by
  simp only [charge,abs_sub_comm (i:ℤ) j]

private theorem swap_gain {n a b c d : ℕ} (ab : a < b) (bc : b < c) (cd : c < d)
    (dn : d < n) :
    charge n a b + charge n c d < charge n a c + charge n b d ∧
    charge n a d + charge n b c < charge n a c + charge n b d := by
  have ab' : (a:ℤ) < b := by exact_mod_cast ab
  have bc' : (b:ℤ) < c := by exact_mod_cast bc
  have cd' : (c:ℤ) < d := by exact_mod_cast cd
  have dn' : (d:ℤ) < n := by exact_mod_cast dn
  unfold charge
  simp only [abs_of_pos (sub_pos.mpr ab'),abs_of_pos (sub_pos.mpr bc'),abs_of_pos (sub_pos.mpr cd'),
    abs_of_pos (sub_pos.mpr (ab'.trans bc')),abs_of_pos (sub_pos.mpr (bc'.trans cd')),
    abs_of_pos (sub_pos.mpr (ab'.trans (bc'.trans cd')))]
  constructor
  · linarith only [mul_pos (sub_pos.mpr bc') (show (0:ℤ) < n-((d:ℤ)-a) by omega)]
  linarith only [mul_pos (sub_pos.mpr ab') (sub_pos.mpr cd')]

theorem crossed_cost {n a b c d x y v w : ℕ} (ab : a < b) (bc : b < c) (cd : c < d)
    (dn : d < n) (p : EitherWay x y a c) (q : EitherWay v w b d) :
    charge n x w + charge n v y < charge n x y + charge n v w := by
  obtain ⟨l,r⟩ := swap_gain ab bc cd dn
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact r
  · rw [symmetric_charge n v y,symmetric_charge n v w]
    exact l
  · rw [symmetric_charge n x y,symmetric_charge n v y,add_comm (charge n x w)]
    exact l
  rw [symmetric_charge n x y,symmetric_charge n v w,symmetric_charge n x w,
    symmetric_charge n v y,add_comm (charge n w x)]
  exact r

end VertexDecision.SectorOrder
