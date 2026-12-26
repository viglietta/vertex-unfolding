import Std

namespace Bloom.Digits

structure Column (α : Type) where
  labels : List α
  digit : Nat

namespace Column
variable {α : Type}
abbrev Table (α : Type) := List (Column α)

def numeral (f : Column α → Nat) : Table α → Nat
  | [] => 0
  | c::cs => f c + 10 * numeral f cs

def value (bits : α → Bool) (c : Column α) : Nat :=
  (c.labels.map (fun i => (bits i).toNat)).sum

def coeff [DecidableEq α] (cs : Table α) (i : α) : Nat := numeral (fun c => c.labels.count i) cs
def total (is : List α) (bits : α → Bool) (a : α → Nat) : Nat :=
  (is.map (fun i => if bits i then a i else 0)).sum

def Good (cs : Table α) : Prop :=
  ∀ c ∈ cs, c.digit ≤ c.labels.length ∧ c.labels.length ≤ 5

theorem value_bound (bits : α → Bool) (c : Column α) : value bits c ≤ c.labels.length := by
  unfold value
  induction c.labels with
  | nil => simp
  | cons i is ih => cases e : bits i <;> simp [e] <;> omega

theorem total_add (is : List α) (b : α → Bool) (f g : α → Nat) :
    total is b (fun i => f i + g i) = total is b f + total is b g := by
  unfold total
  induction is with
  | nil => simp
  | cons i is ih => simp only [List.map_cons,List.sum_cons]; cases b i <;> simp_all <;> omega

theorem total_ten (is : List α) (b : α → Bool) (f : α → Nat) :
    total is b (fun i => 10*f i) = 10 * total is b f := by
  unfold total
  induction is with
  | nil => simp
  | cons i is ih => simp only [List.map_cons,List.sum_cons]; cases b i <;> simp_all <;> omega

theorem total_zero (is : List α) (b : α → Bool) :
    total is b (fun _ => 0) = 0 := by
  unfold total
  induction is <;> simp_all

section
variable [DecidableEq α]

theorem total_single (is : List α) (b : α → Bool) (k : α) (nd : is.Nodup) :
    total is b (fun i => if k = i then 1 else 0) = if k ∈ is then (b k).toNat else 0 := by
  induction is with
  | nil => simp [total]
  | cons i is ih =>
    obtain ⟨ni,tail⟩ := List.nodup_cons.mp nd
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih tail]
    by_cases e : k = i
    · subst k
      cases b i <;> simp [ni]
    · simp [e]

theorem total_count (is : List α) (b : α → Bool) (xs : List α)
    (nd : is.Nodup) (all : ∀ i, i ∈ is) :
    total is b (fun i => xs.count i) = (xs.map (fun i => (b i).toNat)).sum := by
  induction xs with
  | nil => exact total_zero is b
  | cons k xs ih =>
    have e : (fun i => (k::xs).count i) =
        (fun i => xs.count i + if k = i then 1 else 0) := by
      funext i
      simp [List.count_cons]
    rw [e,total_add,ih,total_single is b k nd,ite_eq_left (all k),List.map_cons,List.sum_cons,Nat.add_comm]

theorem dot (is : List α) (b : α → Bool) (cs : Table α)
    (nd : is.Nodup) (all : ∀ i, i ∈ is) :
    total is b (coeff cs) = numeral (value b) cs := by
  induction cs with
  | nil => exact total_zero is b
  | cons c cs ih =>
    change total is b (fun i => c.labels.count i + 10 * coeff cs i) =
      value b c + 10 * numeral (value b) cs
    rw [total_add,total_ten,ih,total_count is b _ nd all]
    rfl

theorem coeff_positive (cs : Table α) (i : α) (p : ∃ c ∈ cs, i ∈ c.labels) :
    0 < coeff cs i := by
  induction cs with
  | nil => simp at p
  | cons c cs ih =>
    change 0 < c.labels.count i + 10 * coeff cs i
    obtain ⟨d,mem,h⟩ := p
    rcases List.mem_cons.mp mem with rfl|tail
    · have := List.count_pos_iff.mpr h
      omega
    · have := ih ⟨d,tail,h⟩
      omega

end

theorem no_carry (bits : α → Bool) (cs : Table α) (good : Good cs) :
    numeral (value bits) cs = numeral digit cs ↔ ∀ c ∈ cs, value bits c = c.digit := by
  induction cs with
  | nil => simp [numeral]
  | cons c cs ih =>
    have p := good c (by simp)
    have q := value_bound bits c
    rw [numeral,numeral,List.forall_mem_cons,← ih (fun d hd => good d (List.mem_cons_of_mem _ hd))]
    omega

theorem size (f : Column α → Nat) (cs : Table α) (small : ∀ c ∈ cs, f c ≤ 5) :
    numeral f cs < 2 ^ (4 * cs.length) := by
  induction cs with
  | nil => simp [numeral]
  | cons c cs ih =>
    have hc := small c (by simp)
    specialize ih (fun d hd => small d (List.mem_cons_of_mem _ hd))
    rw [numeral,List.length_cons,Nat.mul_add,Nat.pow_add]
    omega

theorem coeff_size [DecidableEq α] (cs : Table α) (i : α) (ok : Good cs) :
    coeff cs i < 2 ^ (4 * cs.length) := by
  apply size
  intro c hc
  exact Nat.le_trans List.count_le_length ((ok c hc).2)

theorem bounds (cs : Table α) (good : Good cs) (b : α → Bool) :
    numeral digit cs ≤ numeral (value (fun _ => true)) cs ∧
    numeral (value b) cs ≤ numeral (value (fun _ => true)) cs := by
  induction cs with
  | nil => simp [numeral]
  | cons c cs ih =>
    specialize ih (fun d hd => good d (List.mem_cons_of_mem _ hd))
    have eq : value (fun _ => true) c = c.labels.length := by
      unfold value
      induction c.labels <;> simp_all [Nat.add_comm]
    have t := good c (by simp)
    have v := value_bound b c
    simp only [numeral,eq]
    omega

end Column
end Bloom.Digits
