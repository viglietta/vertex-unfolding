import VertexDecision.TableSize

namespace VertexDecision.Binary
open RealSystem.Circuit

abbrev Word := List Bool
abbrev Reader (X : Type) := Word → Option (X × Word)

def unary (n : ℕ) := List.replicate n true ++ [false]

def count : Reader ℕ
  | [] => none
  | false :: w => some (0,w)
  | true :: w => (count w).map fun t => (t.1+1,t.2)

theorem count_ok (n : ℕ) (w : Word) : count (unary n ++ w) = some (n,w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change count (true :: (unary n ++ w)) = _
    rw [count,ih]
    rfl

def low : ℕ → ℕ → Word
  | 0, _ => []
  | k+1, n => decide (n%2 = 1) :: low k (n/2)

def readLow : ℕ → Reader ℕ
  | 0, w => some (0,w)
  | _+1, [] => none
  | k+1, b::w => (readLow k w).map fun t => (2*t.1 + b.toNat,t.2)

theorem low_length (k n : ℕ) : (low k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [low,ih]

theorem low_ok {k n : ℕ} (h : n < 2^k) (w : Word) :
    readLow k (low k n ++ w) = some (n,w) := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simp at h; exact h
    subst n
    rfl
  | succ k ih =>
    rw [pow_succ] at h
    rw [low,List.cons_append,readLow,ih (n:=n/2) (by omega)]
    have e : 2*(n/2)+(decide (n%2 = 1)).toNat = n := by
      by_cases a : n%2 = 1
      · rw [decide_eq_true a]; simp only [Bool.toNat_true]; omega
      · rw [decide_eq_false a]; simp only [Bool.toNat_false]; omega
    simp only [Option.map_some,e]

def number (n : ℕ) := unary (n.log2+1) ++ low (n.log2+1) n

def readNumber : Reader ℕ := fun w =>
  (count w).bind fun t => readLow t.1 t.2

theorem number_ok (n : ℕ) (w : Word) :
    readNumber (number n ++ w) = some (n,w) := by
  simp only [number,List.append_assoc,readNumber,count_ok,Option.bind_some]
  exact low_ok Nat.lt_log2_self w

theorem number_length (n : ℕ) : (number n).length = 2*(n.log2+1)+1 := by
  simp [number,unary,low_length]; omega

def integer (z : ℤ) := decide (z < 0) :: number z.natAbs
def readInt : Reader ℤ
  | [] => none
  | b::w => (readNumber w).map fun t => (if b then -(t.1:ℤ) else (t.1:ℤ),t.2)

theorem int_ok (z : ℤ) (w : Word) : readInt (integer z ++ w) = some (z,w) := by
  simp only [integer,List.cons_append,readInt,number_ok,Option.map_some,decide_eq_true_eq]
  split <;> congr 2 <;> omega

theorem integer_length (z : ℤ) : (integer z).length = 2*(digits z+1) := by
  rw [integer,List.length_cons,number_length,digits]
  omega

end VertexDecision.Binary
