import VertexDecision.ReadTermFee

namespace VertexDecision.Binary
open ETR RealSystem.Circuit

def bodyFee (n : ℕ) : ℕ → Word → ℕ
  | k+1,false::true::_::w | k+1,true::false::false::w => pairFee (readTerm n k) (termFee n k) w
  | k+1,true::false::true::w | k+1,true::true::w => pairFee (readBody n k) (bodyFee n k) w
  | _,_ => 3

theorem body_paid (n k : ℕ) : Billed (readBody n k) (bodyFee n k) mass := by
  induction k with
  | zero =>
    intro w
    simp only [readBody,bodyFee,Fee]; omega
  | succ k ih =>
    intro w
    match w with
    | false::false::b::v =>
      simp only [readBody,bodyFee,Fee,List.length_cons,mass]; omega
    | false::true::false::v =>
      exact pair_ok (g:=mass) (term_paid n k) Formula.eq (fun _ _ => rfl) v
        (false::true::false::v) (by simp only [List.length_cons]; omega)
    | false::true::true::v =>
      exact pair_ok (g:=mass) (term_paid n k) Formula.le (fun _ _ => rfl) v
        (false::true::true::v) (by simp only [List.length_cons]; omega)
    | true::false::false::v =>
      exact pair_ok (g:=mass) (term_paid n k) Formula.lt (fun _ _ => rfl) v
        (true::false::false::v) (by simp only [List.length_cons]; omega)
    | true::false::true::v =>
      exact pair_ok (g:=mass) ih Formula.and (fun _ _ => rfl) v
        (true::false::true::v) (by simp only [List.length_cons]; omega)
    | true::true::v =>
      exact pair_ok (g:=mass) ih Formula.or (fun _ _ => rfl) v
        (true::true::v) (by simp only [List.length_cons]; omega)
    | [] | [_] | [false,false] | [false,true] | [true,false] =>
      simp only [readBody,bodyFee,Fee]; omega

def rawFee (w : Word) :=
  firstOne w + match count w with
    | none => 0
    | some (n,x) => bodyFee n x.length x

theorem raw_paid : Billed readInput rawFee (fun t => inputLength t.2) := by
  intro w
  have a := first_ok w
  unfold Fee at a
  unfold rawFee readInput
  cases h : count w with
  | none => rw [h] at a; simp only [Option.bind_none,Fee]; omega
  | some z =>
    obtain ⟨n,x⟩ := z
    rw [h] at a
    dsimp only at a
    have b := body_paid n x.length x
    unfold Fee at b
    simp only [Option.bind_some]
    cases e : readBody n x.length x with
    | none =>
      rw [e] at b
      simp only [Option.map_none,Fee]; omega
    | some z =>
      obtain ⟨t,v⟩ := z
      rw [e] at b
      simp only [Option.map_some,Fee,inputLength,length,Fintype.card_fin]
      omega

theorem trial_length (x : Word) : inputLength (trial x).2 ≤ x.length+2 := by
  have a := raw_paid x
  unfold Fee at a
  unfold trial
  cases e : readInput x with
  | none =>
    change (Fintype.card (Fin 0) + 1) + 1 ≤ x.length + 2
    rw [Fintype.card_fin]; omega
  | some z =>
    obtain ⟨t,v⟩ := z
    rw [e] at a
    change inputLength t.2 ≤ _
    exact (Nat.le_add_right _ _).trans (a.2.trans (Nat.le_add_right _ _))

def parseCost (w : Word) :=
  w.length + rawFee w + 2*(sentence (trial w).2).length + 1

theorem parse_bound (w : Word) : parseCost w ≤ 28*(w.length+2)^2 := by
  have h := (sentence_size (trial w).2).2.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (trial_length w) 2))
  have a := raw_paid.total w
  unfold parseCost
  nlinarith

end VertexDecision.Binary
