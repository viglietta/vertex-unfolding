import Bloom.LongBinary
import Bloom.Logic

namespace Bloom.Long
open Logic (Word)
variable {k : Nat}

abbrev V (k : Nat) := Word (k+2)
def source (k : Nat) : V k := Fin.cases true (Fin.cases false (fun _ => false))
def target (k : Nat) : V k := Fin.cases false (Fin.cases true (fun _ => true))
def holder (x : Word k) : V k := Fin.cases false (Fin.cases false x)
def data (x : V k) : Word k := fun i => x i.succ.succ
def normal (x : V k) := x 0 = false ∧ x (Fin.succ 0) = false
def valid (x : V k) := x = source k ∨ x = target k ∨ normal x

def Next (x y : V k) :=
  (x = source k ∧ y = holder (fun _ => false)) ∨
  (x = holder (fun _ => true) ∧ y = target k) ∨
  (normal x ∧ normal y ∧ num (data y) = num (data x) + 1)

def Adj (x y : V k) := (x = y ∧ valid x) ∨ Next x y ∨ Next y x

def rank (x : V k) :=
  if x 0 then 0 else if x (Fin.succ 0) then 2^k+1 else num (data x)+1

@[simp] theorem rank_source : rank (source k) = 0 := rfl
@[simp] theorem rank_target : rank (target k) = 2^k+1 := rfl
@[simp] theorem data_holder (v : Word k) : data (holder v) = v := by
  funext i
  simp [data,holder]
@[simp] theorem rank_holder (v : Word k) : rank (holder v) = num v+1 := by
  unfold rank
  rw [data_holder]
  rfl

theorem symm {x y : V k} (a : Adj x y) : Adj y x := by
  rcases a with ⟨rfl,h⟩ | h | h
  · exact .inl ⟨rfl,h⟩
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem next_valid {x y : V k} (e : Next x y) : valid x ∧ valid y := by
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨h,f,_⟩
  · exact ⟨.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩
  · exact ⟨.inr (.inr ⟨rfl,rfl⟩),.inr (.inl rfl)⟩
  · exact ⟨.inr (.inr h),.inr (.inr f)⟩

theorem adj_valid {x y : V k} (e : Adj x y) : valid x := by
  rcases e with ⟨_,h⟩ | h | h
  · exact h
  · exact (next_valid h).1
  · exact (next_valid h).2

theorem unique_source {x y : V k} (e : Adj x y) (s : x 0 = true) : x = source k := by
  rcases adj_valid e with h | rfl | h
  · exact h
  · contradiction
  · rw [h.1] at s; contradiction

theorem unique_target {x y : V k} (e : Adj x y) (s : y (Fin.succ 0) = true) :
    y = target k := by
  rcases adj_valid (symm e) with rfl | h | h
  · contradiction
  · exact h
  · rw [h.2] at s; contradiction

theorem rank_next {x y : V k} (e : Next x y) : rank y = rank x + 1 := by
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨h,f,r⟩
  · simp
  · simp
  · unfold rank; rw [h.1,h.2,f.1,f.2,r]; rfl

abbrev Steps (x y : V k) (n : Nat) := Count Adj (fun _ _ => 1) x y n

theorem rank_le {x y : V k} {n : Nat} (p : Steps x y n) : rank y ≤ rank x + n := by
  induction p with
  | stay => exact Nat.le_refl _
  | @step a b c n e _ ih =>
    change rank c ≤ rank a + (1 + n)
    rcases e with ⟨rfl,_⟩ | h | h
    · omega
    · have := rank_next h; omega
    · have := rank_next h; omega

theorem visit {n : Nat} (h : n < 2^k) :
    Steps (holder (k := k) (fun _ => false)) (holder (binary k n)) n := by
  induction n with
  | zero =>
    have eq : binary k 0 = fun _ => false := injective (by rw [num_binary k 0 h,num_false])
    rw [eq]
    exact .stay _
  | succ n ih =>
    have m : n < 2^k := by omega
    apply (ih m).trans
    apply Count.single
    exact .inr (.inl (.inr (.inr ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,
      by rw [data_holder,data_holder,num_binary k n m,num_binary k _ h]⟩)))

theorem path (k : Nat) : Steps (source k) (target k) (2^k+1) := by
  have last := num_true (k := k)
  have h : 2^k-1 < 2^k := by omega
  have p := visit h
  have eq : binary k (2^k-1) = fun _ => true :=
    injective (by rw [num_binary k _ h]; omega)
  rw [eq] at p
  have f : Steps (source k) (holder (k := k) (fun _ => false)) 1 :=
    Count.single (.inr (.inl (.inl ⟨rfl,rfl⟩)))
  have g : Steps (holder (k := k) (fun _ => true)) (target k) 1 :=
    Count.single (.inr (.inl (.inr (.inl ⟨rfl,rfl⟩))))
  rw [show 2^k+1 = 1+(2^k-1)+1 by omega]
  exact (f.trans p).trans g

end Bloom.Long
