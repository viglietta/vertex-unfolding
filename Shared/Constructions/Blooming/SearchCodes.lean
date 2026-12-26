import Blooming.Search

namespace Bloom.Search.Binary
open Bridge
abbrev Word := Controller.Word
variable {n : Nat}

def unary (a : Nat) : Word := List.replicate a true ++ [false]

theorem unary_length (a : Nat) : (unary a).length = a+1 := by
  simp [unary]

theorem unary_read (a b : Nat) (x y : Word) :
    unary a ++ x = unary b ++ y ↔ a = b ∧ x = y := by
  induction a generalizing b with
  | zero => cases b <;> simp [unary,List.replicate_succ]
  | succ a ih =>
    cases b with
    | zero => simp [unary,List.replicate_succ]
    | succ b =>
      change true :: (unary a ++ x) = true :: (unary b ++ y) ↔ _
      simp [ih]

def index : Param n → Nat
  | .inl (f,k) => 7*f.val+k.val
  | .inr (.inl f) => 7*f.val+3
  | .inr (.inr (j,k)) => 7*j.val+4+k.val

def name : Key n → Nat
  | .inl _ => 0
  | .inr (.inl f) => 1+13*f.val
  | .inr (.inr (b,l,f,k)) => 2+13*f.val+6*b.toNat+3*l.toNat+k.val

theorem index_bound (p : Param n) : index p < 7*n+4 := by
  rcases p with ⟨f,k⟩ | (f|⟨j,k⟩) <;> simp only [index] <;> omega

theorem name_bound (p : Key n) : name p < 13*n+14 := by
  rcases p with _ | (f|⟨b,l,f,k⟩) <;> simp only [name]
  · omega
  · omega
  have := b.toNat_le
  have := l.toNat_le
  omega

theorem index_inj : Function.Injective (index (n := n)) := by
  intro p q
  rcases p with ⟨f,k⟩ | (f|⟨j,k⟩) <;>
    rcases q with ⟨g,h⟩ | (g|⟨i,h⟩) <;> simp [index] <;> grind

theorem name_inj : Function.Injective (name (n := n)) := by
  intro p q
  rcases p with _ | (f|⟨b,l,f,k⟩) <;>
    rcases q with _ | (g|⟨c,r,g,h⟩) <;> simp [name]
  all_goals try cases b
  all_goals try cases l
  all_goals try cases c
  all_goals try cases r
  all_goals grind

def term : Term n → Word
  | .zero => unary 0
  | .one => unary 1
  | .param p => unary 2 ++ unary (index p)
  | .var k => unary 3 ++ unary (name k)
  | .add a b => unary 4 ++ term a ++ term b
  | .sub a b => unary 5 ++ term a ++ term b
  | .mul a b => unary 6 ++ term a ++ term b

theorem term_inj (a b : Term n) (x y : Word)
    (h : term a ++ x = term b ++ y) : a = b ∧ x = y := by
  induction a generalizing b x y with
  | zero | one => cases b <;> simp [term,List.append_assoc,unary_read] at h ⊢; assumption
  | param p =>
    cases b <;> simp [term,List.append_assoc,unary_read] at h ⊢
    exact ⟨index_inj h.1,h.2⟩
  | var k =>
    cases b <;> simp [term,List.append_assoc,unary_read] at h ⊢
    exact ⟨name_inj h.1,h.2⟩
  | add a c i j | sub a c i j | mul a c i j =>
    cases b <;> simp [term,List.append_assoc,unary_read] at h ⊢
    obtain ⟨rfl,h'⟩ := i _ _ _ h
    obtain ⟨rfl,rfl⟩ := j _ _ _ h'
    simp

theorem term_cost (a : Term n) : (term a).length ≤ nodes a * (13*n+18) := by
  induction a with
  | zero | one => simp [term,nodes,unary_length]
  | var k =>
    have := name_bound k
    simp [term,nodes,unary_length]
    omega
  | param p =>
    have := index_bound p
    simp [term,nodes,unary_length]
    omega
  | add x y i j | sub x y i j | mul x y i j =>
    simp only [term,nodes,List.length_append,unary_length,Nat.add_mul,Nat.one_mul]
    omega

def tag : Cmp → Nat
  | .eq => 0
  | .lt => 1
  | .le => 2

theorem tag_inj : Function.Injective tag := by
  intro a b
  cases a <;> cases b <;> simp [tag]

def block : Block n → Word
  | [] => []
  | a::xs => unary (tag a.cmp) ++ (term a.lhs ++ (term a.rhs ++ block xs))

theorem block_inj : Function.Injective (block (n:=n)) := by
  have ne (c : Cmp) (w : Word) : unary (tag c) ++ w ≠ [] := by
    intro h
    have l := congrArg List.length h
    simp [unary_length] at l
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys => exact ((ne b.cmp _) h.symm).elim
  | cons a xs ih =>
    cases ys with
    | nil => exact ((ne a.cmp _) h).elim
    | cons b ys =>
      obtain ⟨c,u,v⟩ := a
      obtain ⟨d,w,z⟩ := b
      rw [block,block,unary_read] at h
      obtain ⟨p,q⟩ := h
      obtain rfl := tag_inj p
      obtain ⟨rfl,q⟩ := term_inj u w _ _ q
      obtain ⟨vz,tail⟩ := term_inj v z _ _ q
      rw [vz,ih tail]

theorem block_cost (xs : Block n) : (block xs).length ≤ cost xs * (13*n+18) := by
  induction xs with
  | nil => simp [block,cost]
  | cons a xs ih =>
    have hu := term_cost a.lhs
    have hv := term_cost a.rhs
    have tag_bound : tag a.cmp ≤ 2 := by cases a.cmp <;> decide
    rw [block,List.length_append,List.length_append,List.length_append,unary_length]
    change _ ≤ (1+nodes a.lhs+nodes a.rhs+cost xs)*(13*n+18)
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul, Nat.one_mul]
    omega

end Bloom.Search.Binary
