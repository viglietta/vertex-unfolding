import VertexDecision.BinaryTable

namespace VertexDecision.Binary
open ETR RealSystem.Circuit

variable {n : ℕ}

def pairRead {X Y : Type} (r : Reader X) (f : X → X → Y) : Reader Y := fun w =>
  (r w).bind fun x => (r x.2).map fun y => (f x.1 y.1,y.2)

def term : Term (Fin n) → Word
  | .var i => false :: false :: number i.val
  | .int z => false :: true :: integer z
  | .add a b => true :: false :: false :: (term a ++ term b)
  | .sub a b => true :: false :: true :: (term a ++ term b)
  | .mul a b => true :: true :: (term a ++ term b)

def readTerm (n : ℕ) : ℕ → Reader (Term (Fin n))
  | _+1,false::false::w => (readNumber w).bind fun t =>
    (Table.decode n t.1).map fun i => (.var i,t.2)
  | _+1,false::true::w => (readInt w).map fun t => (.int t.1,t.2)
  | k+1,true::false::false::w => pairRead (readTerm n k) .add w
  | k+1,true::false::true::w => pairRead (readTerm n k) .sub w
  | k+1,true::true::w => pairRead (readTerm n k) .mul w
  | _,_ => none

theorem term_ok (t : Term (Fin n)) (w : Word) (k : ℕ) (h : weight t ≤ k) :
    readTerm n k (term t ++ w) = some (t,w) := by
  induction t generalizing k w with
  | var i =>
    cases k with
    | zero => simp [weight] at h
    | succ k => simp [term,readTerm,number_ok,Table.decode,i.isLt]
  | int z =>
    cases k with
    | zero => simp [weight] at h
    | succ k => simp [term,readTerm,int_ok]
  | add x y a b | sub x y a b | mul x y a b =>
    simp only [weight] at h
    cases k with
    | zero => omega
    | succ k =>
      simp only [term,List.cons_append,List.append_assoc,readTerm,pairRead,
        a _ k (by omega),Option.bind_some,b _ k (by omega),Option.map_some]

theorem term_size (t : Term (Fin n)) :
    weight t ≤ (term t).length ∧ (term t).length ≤ (2*n+6)*weight t := by
  induction t with
  | var i =>
    simp only [term,List.length_cons,number_length,weight,mul_one]
    have := Nat.log2_le_self i.val
    omega
  | int z =>
    simp only [term,List.length_cons,integer_length,weight]
    have h := Nat.mul_le_mul_right (digits z+1) (show 6 ≤ 2*n+6 by omega)
    omega
  | add x y a b | sub x y a b | mul x y a b =>
    simp only [term,List.length_cons,List.length_append,weight,mul_add,mul_one]
    omega

end VertexDecision.Binary
