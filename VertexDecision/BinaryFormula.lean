import VertexDecision.BinaryTerm

namespace VertexDecision.Binary
open ETR RealSystem.Circuit

variable {n : ℕ}

def body : Formula (Fin n) → Word
  | .const b => false :: false :: b :: []
  | .eq a b => false :: true :: false :: (term a ++ term b)
  | .le a b => false :: true :: true :: (term a ++ term b)
  | .lt a b => true :: false :: false :: (term a ++ term b)
  | .and a b => true :: false :: true :: (body a ++ body b)
  | .or a b => true :: true :: (body a ++ body b)

def readBody (n : ℕ) : ℕ → Reader (Formula (Fin n))
  | _+1,false::false::b::w => some (.const b,w)
  | k+1,false::true::false::w => pairRead (readTerm n k) .eq w
  | k+1,false::true::true::w => pairRead (readTerm n k) .le w
  | k+1,true::false::false::w => pairRead (readTerm n k) .lt w
  | k+1,true::false::true::w => pairRead (readBody n k) .and w
  | k+1,true::true::w => pairRead (readBody n k) .or w
  | _,_ => none

theorem body_ok (t : Formula (Fin n)) (w : Word) (k : ℕ) (h : mass t ≤ k) :
    readBody n k (body t ++ w) = some (t,w) := by
  induction t generalizing k w with
  | const b =>
    cases k with
    | zero => simp [mass] at h
    | succ k => rfl
  | eq x y | le x y | lt x y =>
    simp only [mass] at h
    cases k with
    | zero => omega
    | succ k =>
      simp only [body,List.cons_append,List.append_assoc,readBody,pairRead,
        term_ok x _ k (by omega),Option.bind_some,term_ok y _ k (by omega),Option.map_some]
  | and x y a b | or x y a b =>
    simp only [mass] at h
    cases k with
    | zero => omega
    | succ k =>
      simp only [body,List.cons_append,List.append_assoc,readBody,pairRead,
        a _ k (by omega),Option.bind_some,b _ k (by omega),Option.map_some]

theorem body_size (t : Formula (Fin n)) :
    mass t ≤ (body t).length ∧ (body t).length ≤ (2*n+6)*mass t := by
  induction t with
  | const b => simp [mass,body]
  | eq x y | le x y | lt x y =>
    have a := term_size x
    have b := term_size y
    simp only [body,List.length_cons,List.length_append,mass,mul_add,mul_one]
    omega
  | and x y a b | or x y a b =>
    simp only [body,List.length_cons,List.length_append,mass,mul_add,mul_one]
    omega

abbrev Input := Σ v, Formula (Fin v)

def sentence (t : Formula (Fin n)) := unary n ++ body t

def readInput : Reader Input := fun w =>
  (count w).bind fun t =>
    (readBody t.1 t.2.length t.2).map fun y => (⟨t.1,y.1⟩,y.2)

theorem sentence_ok (t : Formula (Fin n)) (w : Word) :
    readInput (sentence t ++ w) = some (⟨n,t⟩,w) := by
  simp only [sentence,readInput,List.append_assoc,count_ok,Option.bind_some]
  have k : mass t ≤ (body t ++ w).length :=
    (body_size t).1.trans (by rw [List.length_append]; omega)
  rw [body_ok t w _ k]
  rfl

theorem sentence_size (t : Formula (Fin n)) :
    inputLength t ≤ (sentence t).length ∧
    (sentence t).length ≤ 9*(inputLength t)^2 := by
  have k := body_size t
  rw [sentence,List.length_append,unary,List.length_append,List.length_replicate,
    List.length_singleton,inputLength,length,Fintype.card_fin]
  constructor
  · omega
  · nlinarith [k.2,Nat.zero_le (mass t)]

end VertexDecision.Binary
