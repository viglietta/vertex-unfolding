import Blooming.SearchTape

namespace Bloom.Search.Binary
open Bridge
variable {n : Nat}

def count : Word → Nat
  | true::w => (count w)+1
  | _ => 0

def number (w : Word) : Nat × Word :=
  let k := count w
  let rest := w.drop (k+1)
  (Controller.value (rest.take k),rest.drop k)

theorem field_eq (k x : Nat) :
    (List.range k).map x.testBit = Controller.field k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,Controller.field]
    have t : x.testBit ∘ Nat.succ = (x/2).testBit := funext (Nat.testBit_succ x)
    rw [t, ih, Nat.testBit_zero]
    simp
    rw [Bool.eq_iff_iff]; simp

theorem count_unary (k : Nat) (w : Word) : count (unary k ++ w) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change count (unary k ++ w)+1 = k+1
    rw [ih]

theorem number_read (x : Nat) (w : Word) : number (Target.natural x ++ w) = (x,w) := by
  let k := x.log2+1
  have e : Target.natural x = unary k ++ Controller.field k x := by
    simp only [Target.natural,field_eq,unary,List.append_assoc]; rfl
  have a (ys) : (unary k ++ ys).drop (k+1) = ys := by
    exact unary_length k ▸ List.drop_left (l₁:=unary k) (l₂:=ys)
  rw [e,List.append_assoc,number,count_unary]
  simp only [a]
  have h : (Controller.field k x).length = k := Controller.length_field _ _
  have take : (Controller.field k x ++ w).take k = Controller.field k x :=
    (congrArg (fun m => (Controller.field k x ++ w).take m) h.symm).trans List.take_left
  have drop : (Controller.field k x ++ w).drop k = w :=
    (congrArg (fun m => (Controller.field k x ++ w).drop m) h.symm).trans List.drop_left
  rw [take,drop,Controller.value_field _ _ Nat.lt_log2_self]

def scalar (w : Word) : ℚ × Word :=
  let x := number w.tail
  let y := number x.2
  (Rat.divInt (if w.headD false then -(x.1 : Int) else x.1) y.1,y.2)

theorem scalar_read (x : ℚ) (w : Word) : scalar (Target.scalar x ++ w) = (x,w) := by
  simp only [Target.scalar, List.append_assoc, List.cons_append,scalar,
    List.tail_cons,List.headD_cons,number_read,decide_eq_true_eq]
  have e : (if x.num < 0 then -(x.num.natAbs : Int) else (x.num.natAbs : Int)) = x.num := by
    split <;> omega
  rw [e,Rat.num_divInt_den]

def skip : Nat → Word → Word
  | 0,w => w
  | k+1,w => skip k (scalar (scalar (scalar w).2).2).2

theorem skip_read (xs : List Target.PointQ) (w : Word) :
    skip xs.length (xs.flatMap Target.point ++ w) = w := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.length_cons,List.flatMap_cons,Target.point,List.append_assoc,skip,scalar_read]
    exact ih

def readMany {A : Type} (get : Word → A × Word) :
    (k : Nat) → Word → (Fin k → A) × Word
  | 0,w => (Fin.elim0,w)
  | k+1,w =>
    let f := get w
    let rest := readMany get k f.2
    (Fin.cases f.1 rest.1,rest.2)

theorem many_read {A : Type} (get : Word → A × Word) (write : A → Word)
    (read : ∀ x w, get (write x ++ w) = (x,w)) (f : Fin n → A) (w : Word) :
    readMany get n ((List.finRange n).flatMap (fun i => write (f i)) ++ w) = (f,w) := by
  induction n with
  | zero =>
    exact Prod.ext (funext fun i => Fin.elim0 i) rfl
  | succ n ih =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map,List.append_assoc,readMany,read]
    simp only [ih (fun i => f i.succ)]
    exact Prod.ext (funext fun i => by cases i using Fin.cases <;> rfl) rfl

end Bloom.Search.Binary
