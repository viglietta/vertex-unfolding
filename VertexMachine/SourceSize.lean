import VertexMachine.SourcePair
open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Array VertexDecision.RealSystem
namespace VertexMachine.Source
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384
variable {A B : Type} {w : A → Word} {u : B → Word}
  {X Y : A → Type} {c : (x : A) → X x → Word} {d : (x : A) → Y x → Word}
  {l : (x : A) → List (X x)} {r : (x : A) → List (Y x)} {m n : A → ℕ}

open Circuit
open Board (sum)
variable {P Q : (x : A) → Plan (Fin (n x))}

theorem slot_size {T : Type} (p : Plan T) (i : p.make.Var) : (slot p i).length ≤ p.make.cost := by
  induction p with
  | input => exact Empty.elim i
  | single p o ih =>
    change ((i : Option p.make.Var).elim ([] : Word) (fun j => false :: slot p j)).length ≤
      (p.make.unary o).cost
    rw [unary_cost]
    cases i with
    | none => simp
    | some j => simp; have := ih j; omega
  | pair p q o ia ib =>
    change ((i : Option (p.make.Var ⊕ q.make.Var)).elim ([] : Word)
      (Sum.elim (fun j => false :: slot p j) (fun j => true :: slot q j))).length ≤
      (p.make.binary q.make o).cost
    rw [binary_cost]
    rcases i with _|j|j
    · simp
    · simp; have := ia j; omega
    · simp; have := ib j; omega
  | _ => exact Nat.zero_le _

theorem wire_size {n : ℕ} (p : Plan (Fin n)) (i : Fin n ⊕ p.make.Var) :
    (wire p i).length ≤ n+p.make.cost+1 := by
  cases i with
  | inl i => simp [wire,sum,key,rep]; omega
  | inr i => simp [wire,sum]; have := slot_size p i; omega

theorem gate_size {n : ℕ} (p : Plan (Fin n)) (g : Gate (Fin n ⊕ p.make.Var)) :
    (gateCode (wire p) g).length ≤ 5*(n+p.make.cost+1)+4 := by
  rw [← gate_eq,record,List.length_cons,List.length_cons,pairWords_length,pairWords_length]
  have := wire_size p (g1 g)
  have := wire_size p (g2 g)
  have := wire_size p (g3 g)
  omega

theorem list_size {T : Type} {f : T → Word} {k : ℕ} (xs : List T)
    (h : ∀ i, (f i).length ≤ k) :
    (encodeList (xs.map f)).length ≤ (2*k+1)*xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    change (pairWords (f i) (encodeList (xs.map f))).length ≤ _
    rw [pairWords_length,List.length_cons,mul_add,mul_one]
    have := h i
    omega

theorem pack_size {n m : ℕ} (p : Plan (Fin n)) (h : p.make.cost ≤ m) :
    (pack p).length ≤ 40*(n+m+1)*(n+m+1) := by
  have a := list_size p.make.en.names (slot_size p)
  have b := list_size p.make.rows (gate_size p)
  rw [p.make.en.length] at a
  have c : Fintype.card p.make.Var ≤ p.make.cost := Nat.le_add_right _ _
  have d : p.make.rows.length ≤ p.make.cost := Nat.le_add_left _ _
  have t := wire_size p p.make.out
  rw [pack,pairWords_length,pairWords_length]
  have s := a.trans (Nat.mul_le_mul (le_refl _) (c.trans h))
  have r := b.trans (Nat.mul_le_mul (le_refl _) (d.trans h))
  nlinarith [Nat.mul_le_mul_right m h]

end
end VertexMachine.Source
