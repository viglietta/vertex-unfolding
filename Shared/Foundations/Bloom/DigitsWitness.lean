import Bloom.DigitsCNF

namespace Bloom.Digits
open Logic (Word Reg encode read Graph)

variable {m g c n : Nat}
def assignment (x y : Word m) (z : Word g) : Var m g → Bool := Sum.elim x (Sum.elim y z)

def truth (σ : Var m g → Bool) (l : Lit m g) := σ l.1 == l.2
def countTrue (σ : Var m g → Bool) (C : Clause m g) :=
  (C.map (fun l => (truth σ l).toNat)).sum
def Models (F : CNF m g) (σ : Var m g → Bool) : Prop :=
  ∀ C ∈ F, ∃ l ∈ C, σ l.1 = l.2
def Edge (F : CNF m g) (x y : Word m) : Prop := ∃ z, Models F (assignment x y z)

theorem count_true (σ : Var m g → Bool) (C : Clause m g) :
    0 < countTrue σ C ↔ ∃ l ∈ C, σ l.1 = l.2 := by
  induction C with
  | nil => simp [countTrue]
  | cons l C ih =>
    change 0 < (truth σ l).toNat + countTrue σ C ↔ _
    by_cases h : σ l.1 = l.2
    · simp [truth,h]; omega
    · have no : truth σ l = false := by rw [truth,beq_eq_false_iff_ne]; exact h
      rw [no,Bool.toNat_false,Nat.zero_add,ih]
      constructor
      · rintro ⟨k,hk,v⟩
        exact ⟨k,List.mem_cons_of_mem _ hk,v⟩
      · rintro ⟨k,hk,v⟩
        rcases List.mem_cons.mp hk with rfl|tail
        · contradiction
        · exact ⟨k,tail,v⟩

theorem count_le (σ : Var m g → Bool) (C : Clause m g) :
    countTrue σ C ≤ C.length :=
  Column.value_bound (truth σ) ⟨C,0⟩

theorem paired (X : Reg n) :
    (∀ i, (X (i,true)).toNat + (X (i,false)).toNat = 1) ↔ X = encode (read X) := by
  constructor
  · intro h
    funext ⟨i,b⟩
    specialize h i
    unfold encode Logic.read
    cases b <;> cases a : X (i,true) <;> cases d : X (i,false) <;> simp_all
  · intro h i
    rw [h]
    cases a : read X i <;> simp [encode,a]

theorem read_encode (x : Word n) : read (encode x) = x := by
  funext i
  simp [Logic.read,encode]

def gates (a : Aux g c → Bool) : Reg g := fun i => a (.inl i)
def fill (z : Word g) (s : Reg c) : Aux g c → Bool := Sum.elim (encode z) s

theorem per_pair (X Y : Reg m) (a : Aux g c → Bool) :
    (∀ v, Column.value (join X Y a) (testPair v) = 1) ↔
    X = encode (read X) ∧ Y = encode (read Y) ∧ gates a = encode (read (gates a)) := by
  rw [←paired,←paired,←paired]
  have fact (v : Var m g) : Column.value (join X Y a) (testPair v) =
      (join X Y a (indicator (v,true))).toNat + (join X Y a (indicator (v,false))).toNat := by
    simp [Column.value,testPair]
  simp only [fact]
  constructor
  · intro h
    exact ⟨fun i => h (.inl i),fun i => h (.inr (.inl i)),fun i => h (.inr (.inr i))⟩
  · rintro ⟨x,y,z⟩ (i | (i | i))
    · exact x i
    · exact y i
    · exact z i

theorem hit {F : CNF m g} (h : Short F) (X Y : Reg m) (a : Aux g F.length → Bool) :
    ell F X Y a = T F ↔
      (X = encode (read X) ∧ Y = encode (read Y) ∧ gates a = encode (read (gates a))) ∧
      (∀ j, Column.value (join X Y a) (testClause F j) = 3) := by
  rw [ell_decimal,T,Column.no_carry _ _ (good h),←per_pair]
  constructor
  · intro p
    exact ⟨fun v => p (testPair v) (List.mem_append_left _ (List.mem_map_of_mem (mem_variable v))),
      fun j => p (testClause F j) (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange j)))⟩
  · rintro ⟨p,q⟩ u hu
    rcases List.mem_append.mp hu with hp|hq
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
      exact p v
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
      exact q j

theorem clause_value (F : CNF m g) (x y : Word m) (z : Word g) (s : Reg F.length)
    (j : Fin F.length) :
    Column.value (join (encode x) (encode y) (fill z s)) (testClause F j) =
    (s (j,true)).toNat + ((s (j,false)).toNat + countTrue (assignment x y z) (F.get j)) := by
  have eq (l : Lit m g) :
      join (encode x) (encode y) (fill z s) (indicator l) = truth (assignment x y z) l := by
    rcases l with ⟨i| (i|i),b⟩ <;> rfl
  simp only [Column.value,testClause,List.map_cons,List.sum_cons,List.map_map,
    Function.comp_def,eq,countTrue]
  rfl

def slack (F : CNF m g) (σ : Var m g → Bool) : Reg F.length :=
  fun p => decide (countTrue σ (F.get p.1) < if p.2 then 3 else 2)

theorem complete {F : CNF m g} (h : Short F) {x y : Word m} {z : Word g}
    (ok : Models F (assignment x y z)) :
    ell F (encode x) (encode y) (fill z (slack F (assignment x y z))) = T F := by
  rw [hit h]
  refine ⟨⟨by rw [read_encode],by rw [read_encode],?_⟩,?_⟩
  · change encode z = encode (read (encode z))
    rw [read_encode]
  · intro j
    rw [clause_value]
    let k := countTrue (assignment x y z) (F.get j)
    have le : k ≤ 3 := Nat.le_trans (count_le _ _) (h _ (List.get_mem F j)).2
    have pos : 0 < k := (count_true _ _).mpr (ok _ (List.get_mem F j))
    change (decide (k < 3)).toNat + ((decide (k < 2)).toNat + k) = 3
    by_cases a : k < 2 <;> by_cases b : k < 3 <;> simp [a,b] <;> omega

theorem sound {F : CNF m g} (h : Short F) (X Y : Reg m) (a : Aux g F.length → Bool)
    (yes : ell F X Y a = T F) :
    X = encode (read X) ∧ Y = encode (read Y) ∧
    Models F (assignment (read X) (read Y) (read (gates a))) := by
  obtain ⟨⟨x,y,z⟩,clauses⟩ := (hit h X Y a).mp yes
  refine ⟨x,y,?_⟩
  intro C mem
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
  have hj := clauses j
  let s : Reg F.length := fun p => a (.inr p)
  have e : a = fill (read (gates a)) s := by
    funext p
    cases p with
    | inl i => exact congrFun z i
    | inr i => rfl
  rw [x,y,e,clause_value] at hj
  apply (count_true _ _).mp
  cases p : s (j,true) <;> cases q : s (j,false) <;> rw [p,q] at hj <;>
    simp only [Bool.toNat_true,Bool.toNat_false] at hj <;> omega

theorem target_iff {F : CNF m g} (h : Short F) (X Y : Reg m) :
    (∃ a, ell F X Y a = T F) ↔
    X = encode (read X) ∧ Y = encode (read Y) ∧ Edge F (read X) (read Y) := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨x,y,z⟩ := sound h _ _ a yes
    exact ⟨x,y,_,z⟩
  · rintro ⟨x,y,z,ok⟩
    rw [x,y]
    exact ⟨_,complete h ok⟩

theorem edge_iff {F : CNF m g} (h : Short F) (x y : Word m) :
    (∃ a, ell F (encode x) (encode y) a = T F) ↔ Edge F x y := by
  rw [target_iff h,read_encode,read_encode]
  simp

end Bloom.Digits
