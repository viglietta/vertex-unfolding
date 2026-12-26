import VertexDecision.ReadFee

namespace VertexDecision.Binary
open ETR RealSystem.Circuit

variable {X Y : Type}

def pairFee (r : Reader X) (c : Word → ℕ) (w : Word) :=
  5 + c w + match r w with
    | some (_,v) => c v
    | none => 0

theorem pair_ok {r : Reader X} {c : Word → ℕ} {m : X → ℕ} {g : Y → ℕ}
    (p : Billed r c m) (f : X → X → Y) (e : ∀ x y, g (f x y) = m x + m y + 1)
    (w v : Word) (k : w.length < v.length) :
    Fee g v (pairRead r f w) (pairFee r c w) := by
  have a := p w
  unfold Fee at a
  unfold pairRead pairFee
  cases u : r w with
  | none =>
    rw [u] at a
    simp only [Option.bind_none,Fee]
    omega
  | some z =>
    obtain ⟨x,s⟩ := z
    rw [u] at a
    have b := p s
    unfold Fee at b
    simp only [Option.bind_some]
    cases l : r s with
    | none =>
      rw [l] at b
      simp only [Option.map_none,Fee]
      omega
    | some z =>
      obtain ⟨y,t⟩ := z
      rw [l] at b
      simp only [Option.map_some,Fee,e]
      omega

def termFee (n : ℕ) : ℕ → Word → ℕ
  | _+1,false::false::w => 5 + numberFee w
  | _+1,false::true::w => 4 + intFee w
  | k+1,true::false::_::w | k+1,true::true::w => pairFee (readTerm n k) (termFee n k) w
  | _,_ => 3

theorem var_ok (n : ℕ) (w : Word) (k : ℕ) :
    Fee weight (false::false::w) (readTerm n (k+1) (false::false::w)) (5+numberFee w) := by
  have p := number_paid w
  unfold Fee at p
  rw [readTerm]
  cases e : readNumber w with
  | none => rw [e] at p; simp only [Option.bind_none,Fee,List.length_cons]; omega
  | some t =>
    obtain ⟨i,v⟩ := t
    rw [e] at p
    simp only [Option.bind_some]
    cases Table.decode n i <;> simp only [Option.map_some,Option.map_none,Fee,List.length_cons,weight] <;> omega

theorem literal_ok (n : ℕ) (w : Word) (k : ℕ) :
    Fee weight (false::true::w) (readTerm n (k+1) (false::true::w)) (4+intFee w) := by
  have p := int_paid w
  unfold Fee at p
  rw [readTerm]
  cases e : readInt w with
  | none => rw [e] at p; simp only [Option.map_none,Fee,List.length_cons]; omega
  | some t =>
    obtain ⟨i,v⟩ := t
    rw [e] at p
    simp only [Option.map_some,Fee,List.length_cons,weight]
    omega

theorem term_paid (n k : ℕ) : Billed (readTerm n k) (termFee n k) weight := by
  induction k with
  | zero =>
    intro w
    simp only [readTerm,termFee,Fee]; omega
  | succ k ih =>
    intro w
    match w with
    | false::false::v => exact var_ok n v k
    | false::true::v => exact literal_ok n v k
    | true::false::false::v =>
      exact pair_ok (g:=weight) ih Term.add (fun _ _ => rfl) v (true::false::false::v) (by simp only [List.length_cons]; omega)
    | true::false::true::v =>
      exact pair_ok (g:=weight) ih Term.sub (fun _ _ => rfl) v (true::false::true::v) (by simp only [List.length_cons]; omega)
    | true::true::v =>
      exact pair_ok (g:=weight) ih Term.mul (fun _ _ => rfl) v (true::true::v) (by simp only [List.length_cons]; omega)
    | [] | [_] | [true,false] => simp only [readTerm,termFee,Fee]; omega

end VertexDecision.Binary
