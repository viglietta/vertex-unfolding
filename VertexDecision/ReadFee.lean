import VertexDecision.BinaryModels

namespace VertexDecision.Binary
open RealSystem.Circuit

variable {X Y : Type}

def Fee (m : X → ℕ) (w : Word) (r : Option (X × Word)) (c : ℕ) : Prop :=
  match r with
  | none => c ≤ 8*(w.length+1)
  | some (x,v) => c+8*v.length ≤ 8*w.length ∧ m x + v.length ≤ w.length

def Billed (r : Reader X) (c : Word → ℕ) (m : X → ℕ) :=
  ∀ w, Fee m w (r w) (c w)

theorem Billed.total {r : Reader X} {c : Word → ℕ} {m : X → ℕ} (p : Billed r c m) (w : Word) :
    c w ≤ 8*(w.length+1) := by
  have e := p w
  unfold Fee at e
  split at e <;> omega

def firstOne : Word → ℕ
  | [] => 1
  | false::_ => 1
  | true::w => 1 + firstOne w

theorem first_ok (w : Word) : Fee (fun n => n+1) w (count w) (firstOne w) := by
  induction w with
  | nil => change 1 ≤ 8*(0+1); decide
  | cons a w ih =>
    cases a with
    | false => simp only [Fee,firstOne,count,List.length_cons]; omega
    | true =>
      rw [count,firstOne]
      unfold Fee at ih ⊢
      cases e : count w with
      | none => rw [e] at ih; simp only [Option.map_none,List.length_cons]; omega
      | some p =>
        obtain ⟨n,v⟩ := p
        rw [e] at ih
        dsimp only at ih
        simp only [Option.map_some,List.length_cons]
        omega

theorem low_size (k : ℕ) (w : Word) :
    ∀ n v, readLow k w = some (n,v) → n < 2^k ∧ k+v.length = w.length := by
  induction k generalizing w with
  | zero =>
    intro n v h
    simp only [readLow,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    simp
  | succ k ih =>
    intro n v h
    cases w with
    | nil => simp [readLow] at h
    | cons b w =>
      rw [readLow] at h
      cases e : readLow k w with
      | none => simp [e] at h
      | some p =>
        obtain ⟨a,t⟩ := p
        have z := ih w a t e
        rw [pow_succ,List.length_cons]
        simp only [e,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        rw [← h.2]
        cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] at h <;> omega

theorem first_size (w : Word) : ∀ k v, count w = some (k,v) →
    firstOne w + v.length = w.length := by
  induction w with
  | nil => simp [count]
  | cons a w ih =>
    intro k v h
    cases a with
    | false =>
      simp only [count,Option.some.injEq,Prod.mk.injEq] at h
      rw [← h.2,firstOne,List.length_cons]; omega
    | true =>
      rw [count] at h
      cases e : count w with
      | none => simp [e] at h
      | some z =>
        obtain ⟨d,u⟩ := z
        simp only [e,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        rw [← h.2,firstOne,List.length_cons]
        have := ih d u e
        omega

def numberFee (w : Word) := firstOne w + match count w with
  | none => 0
  | some (k,v) => 3*min k v.length + 1

theorem number_paid : Billed readNumber numberFee (fun i => i.log2+1) := by
  intro w
  have e := first_ok w
  unfold Fee at e
  unfold numberFee readNumber Fee
  cases h : count w with
  | none =>
    rw [h] at e
    simp only [Option.bind_none]; omega
  | some p =>
    obtain ⟨k,v⟩ := p
    rw [h] at e
    dsimp only at e
    have q := first_size w k v h
    simp only [Option.bind_some]
    cases t : readLow k v with
    | none => omega
    | some z =>
      obtain ⟨n,y⟩ := z
      have b := low_size k v n y t
      have u : n.log2 ≤ k := by
        by_cases a : n = 0
        · simp [a]
        · exact ((Nat.log2_lt a).mpr b.1).le
      omega

def intFee : Word → ℕ
  | [] => 1
  | _::w => 2 + numberFee w

theorem int_paid : Billed readInt intFee digits := by
  intro w
  cases w with
  | nil => change 1 ≤ 8*(0+1); decide
  | cons b w =>
    have e := number_paid w
    unfold Fee at e
    rw [readInt,intFee]
    cases h : readNumber w with
    | none =>
      rw [h] at e
      simp only [Option.map_none,Fee,List.length_cons]; omega
    | some z =>
      obtain ⟨n,v⟩ := z
      rw [h] at e
      dsimp only at e
      cases b <;> simp [Fee,digits] <;> omega

end VertexDecision.Binary
