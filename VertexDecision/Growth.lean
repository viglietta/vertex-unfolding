import VertexDecision.Bounded

namespace VertexDecision.Cap.Pins
open Parameters Outline DiskSection

def Growth (s x y d : ℕ) := x ≤ y*s^d

namespace Growth
variable {s x y z w k l : ℕ}

theorem constant (s x : ℕ) : Growth s x x 0 := by simp [Growth]
theorem linear (s : ℕ) : Growth s s 1 1 := by simp [Growth]
theorem raise (a : Growth s x y k) (h : 1 ≤ s) (e : k ≤ l) : Growth s x y l :=
  Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h e))

theorem mul (a : Growth s x y k) (b : Growth s z w l) : Growth s (x*z) (y*w) (k+l) := by
  unfold Growth
  rw [pow_add,mul_mul_mul_comm]
  exact Nat.mul_le_mul a b

theorem pow (a : Growth s x y k) (m : ℕ) : Growth s (x^m) (y^m) (k*m) := by
  unfold Growth
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left a m

theorem add (a : Growth s x y k) (b : Growth s z w l) (h : 1 ≤ s) :
    Growth s (x+z) (y+w) (max k l) := by
  unfold Growth
  rw [add_mul]
  exact Nat.add_le_add (a.raise h (le_max_left _ _)) (b.raise h (le_max_right _ _))

section
variable (hs : 1 ≤ s)
include hs
local notation "c" => constant s
local notation "v" => linear s

theorem tree {a b i : ℕ} (n : ℕ) (p : Growth s a b i) :
    Growth s (treeBits n (45*s) (4*s) (4*s) a) (treeBits n (45*1) (4*1) (4*1) b)
      (max i 3+1) := by
  have r := (c 45).mul v
  have u := (c 4).mul v
  have f := ((u.add (c 1) hs).pow 2).mul (((c n).add r hs).add (c 12) hs)
  have head := (c 32).mul (((p.add f hs).add (c n) hs).add (c 1) hs)
  have layout := (head.add ((((c 2).mul head).add (c 2) hs).mul u) hs).add (c 1) hs
  have budget := ((((c 3).mul p).add (c 2) hs).add layout hs)
  exact budget.raise hs (by omega)

theorem fixed (n : ℕ) : Growth s (fixedBits n s) (fixedBits n 1) 4 := by
  have r := (c 45).mul v
  have u := (c 4).mul v
  have p := (((c 4).mul (((c n).add (c n) hs).add (c 1) hs)).add (c 2) hs).mul r
  have radius := (u.add ((p.add (c 1) hs).mul r) hs).add (c 2) hs
  have base := (((c n).add (c 5) hs).add radius hs).add (tree hs n (c 1)) hs
  have tune := (c (constructionBits 0 0+1)).mul
    ((c 2000).mul (((base.add r hs).add u hs).add (c 1) hs))
  exact base.add tune hs

theorem steps {a b : ℕ} (m : Growth s a b 4) :
    Growth s (parameterBits a s) (parameterBits b 1) 20 := by
  have r := (c 45).mul v
  have t := (((m.add ((c 11000).mul (m.add (c 1) hs)) hs).add ((c 336).mul r) hs).add
    ((c 212).mul r) hs).add (c 12) hs
  exact ((((c 500000000).mul (t.add (c 1) hs)).add (c 1) hs).pow 5)

theorem before {a b : ℕ} (n : ℕ) (m : Growth s a b 4) :
    Growth s (inputBits n a s) (inputBits n b 1) 21 := by
  have r := (c 45).mul v
  have t := steps hs m
  have f := ((m.add (tree hs n t) hs).add ((c 3).mul t) hs).add (c 2) hs
  have q := (c 53000).mul (((f.add ((c 11000).mul (m.add (c 1) hs)) hs).add
    ((c 336).mul r) hs).add (c 1) hs)
  exact (q.add ((c 212).mul r) hs).add (c 1) hs

theorem bound (n : ℕ) : Growth s (finalBits n s) (finalBits n 1) 22 := by
  have r := (c 45).mul v
  have d := (c 212).mul r
  have l := before hs n (fixed hs n)
  have m := (((c 96).mul l).add (c 200) hs).add ((d.add (c 30) hs).mul d) hs
  exact (m.mul (((c 6789).mul r).mul (c 3))).add m hs

end
end Growth
end VertexDecision.Cap.Pins
