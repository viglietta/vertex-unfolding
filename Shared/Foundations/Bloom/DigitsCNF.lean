import Bloom.DigitsDecimal
import Bloom.LogicBase

namespace Bloom.Digits
open Logic (Pair pairs Word Reg Low encode read State Test Graph)

abbrev Aux (g c : Nat) := Sum (Pair g) (Pair c)
abbrev Var (m g : Nat) := Sum (Fin m) (Sum (Fin m) (Fin g))
abbrev Lit (m g : Nat) := Var m g × Bool
abbrev Clause (m g : Nat) := List (Lit m g)
abbrev CNF (m g : Nat) := List (Clause m g)

def auxiliaries (g c : Nat) : List (Aux g c) := (pairs g).map Sum.inl ++ (pairs c).map Sum.inr
def variables (m g : Nat) : List (Var m g) := (List.finRange m).map Sum.inl ++
  ((List.finRange m).map Sum.inl ++ (List.finRange g).map Sum.inr).map Sum.inr
def sites (m g c : Nat) : List (Low m (Aux g c)) := (pairs m).map Sum.inl ++
  ((pairs m).map Sum.inl ++ (auxiliaries g c).map Sum.inr).map Sum.inr

variable {m g c n : Nat}

theorem mem_pair (i : Pair n) : i ∈ pairs n := by
  rcases i with ⟨i,b⟩
  cases b <;> simp [pairs]

theorem pairs_nodup (n : Nat) : (pairs n).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun i _ => by simp, (List.nodup_finRange n).imp ?_⟩
  intro a b ne
  simp [ne]

theorem pairs_length (n : Nat) : (pairs n).length = 2*n := by
  rw [pairs,List.length_flatMap]
  have h (xs : List (Fin n)) : (xs.map fun _ => 2).sum = 2*xs.length := by
    induction xs with
    | nil => simp
    | cons a xs ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons]; omega
  exact (h _).trans (by rw [List.length_finRange])

private theorem sum_nd {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.map Sum.inl ++ ys.map Sum.inr).Nodup := by
  refine List.nodup_append.mpr ⟨List.pairwise_map.mpr (hx.imp (fun h e => h (Sum.inl.inj e))),
    List.pairwise_map.mpr (hy.imp (fun h e => h (Sum.inr.inj e))),?_⟩
  intro i hi j hj
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
  intro e
  contradiction

theorem aux_nodup (g c : Nat) : (auxiliaries g c).Nodup :=
  sum_nd (pairs_nodup _) (pairs_nodup _)

theorem mem_aux (i : Aux g c) : i ∈ auxiliaries g c := by
  cases i <;> simp [auxiliaries,mem_pair]

theorem aux_length (g c : Nat) : (auxiliaries g c).length = 2*g + 2*c := by
  simp [auxiliaries,pairs_length]

theorem mem_variable (i : Var m g) : i ∈ variables m g := by
  rcases i with _|(_|_) <;> simp [variables]

theorem sites_nodup (m g c : Nat) : (sites m g c).Nodup :=
  sum_nd (pairs_nodup _) (sum_nd (pairs_nodup _) (aux_nodup _ _))

theorem mem_site (i : Low m (Aux g c)) : i ∈ sites m g c := by
  rcases i with _|(_|_) <;> simp [sites,mem_pair,mem_aux]

def join (X Y : Reg m) (a : Aux g c → Bool) : Low m (Aux g c) → Bool :=
  Sum.elim X (Sum.elim Y a)

def indicator (l : Lit m g) : Low m (Aux g c) :=
  match l with
  | (.inl i,b) => .inl (i,b)
  | (.inr (.inl i),b) => .inr (.inl (i,b))
  | (.inr (.inr i),b) => .inr (.inr (.inl (i,b)))

def filler (i : Fin c) (b : Bool) : Low m (Aux g c) := .inr (.inr (.inr (i,b)))

def testPair (i : Var m g) : Column (Low m (Aux g c)) :=
  ⟨[indicator (i,true),indicator (i,false)],1⟩

def testClause (F : CNF m g) (j : Fin F.length) : Column (Low m (Aux g F.length)) :=
  ⟨filler j true :: filler j false :: (F.get j).map indicator,3⟩

def table (F : CNF m g) := (variables m g).map testPair ++ (List.finRange F.length).map (testClause F)
def Short (F : CNF m g) : Prop := ∀ C ∈ F, 1 ≤ C.length ∧ C.length ≤ 3
def weight (F : CNF m g) : Low m (Aux g F.length) → Nat := Column.coeff (table F)
def T (F : CNF m g) : Nat := Column.numeral Column.digit (table F)
def test (F : CNF m g) (i j : Fin m) : Test m (Aux g F.length) :=
  ⟨weight F,auxiliaries _ _,mem_aux,aux_nodup _ _,T F,i,j⟩
def ell (F : CNF m g) (X Y : Reg m) (a : Aux g F.length → Bool) :=
  Logic.sumBits (pairs m) (fun i => weight F (.inl i)) X +
  Logic.sumBits (pairs m) (fun i => weight F (.inr (.inl i))) Y +
  Logic.sumBits (auxiliaries g F.length) (fun i => weight F (.inr (.inr i))) a
def K (F : CNF m g) := ell F (fun _ => true) (fun _ => true) (fun _ => true)

theorem column_count (F : CNF m g) : (table F).length = m + (m+g) + F.length := by
  simp [table,variables,Nat.add_assoc]

theorem good {F : CNF m g} (s : Short F) : Column.Good (table F) := by
  intro c hc
  rcases List.mem_append.mp hc with p|q
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp p
    simp [testPair]
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp q
    have h := s (F.get j) (List.get_mem _ _)
    simp only [testClause,List.length_cons,List.length_map]
    omega

theorem weight_pos (F : CNF m g) (i : Low m (Aux g F.length)) : 0 < weight F i := by
  have p (v : Var m g) (b : Bool) : 0 < weight F (indicator (v,b)) := by
    apply Column.coeff_positive
    refine ⟨testPair v,List.mem_append_left _ (List.mem_map_of_mem (mem_variable v)),?_⟩
    cases b <;> simp [testPair]
  rcases i with ⟨i,b⟩|(⟨j,d⟩|(⟨v,h⟩|⟨k,e⟩))
  · exact p (.inl i) b
  · exact p (.inr (.inl j)) d
  · exact p (.inr (.inr v)) h
  · apply Column.coeff_positive
    refine ⟨testClause F k,List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange k)),?_⟩
    cases e <;> simp [testClause,filler]

theorem ell_decimal (F : CNF m g) (X Y : Reg m) (a : Aux g F.length → Bool) :
    ell F X Y a = Column.numeral (Column.value (join X Y a)) (table F) := by
  rw [←Column.dot _ _ _ (sites_nodup m g F.length) mem_site]
  simp only [Column.total,sites,List.map_append,List.sum_append,List.map_map,
    Function.comp_def,join,ell,Logic.sumBits,weight,Nat.add_assoc]
  rfl

theorem K_decimal (F : CNF m g) :
    K F = Column.numeral (Column.value (fun _ => true)) (table F) := by
  rw [K,ell_decimal]
  have e : join (m:=m) (g:=g) (c:=F.length) (fun _ => true) (fun _ => true) (fun _ => true)
    = fun _ => true := by funext i; rcases i with _|(_|_) <;> rfl
  rw [e]

theorem ell_le {F : CNF m g} (s : Short F) (X Y : Reg m) (a : Aux g F.length → Bool) :
    ell F X Y a ≤ K F := by
  rw [ell_decimal,K_decimal]
  exact (Column.bounds _ (good s) _).2

theorem T_le {F : CNF m g} (s : Short F) : T F ≤ K F := by
  rw [K_decimal]
  exact (Column.bounds _ (good s) (fun _ => false)).1

theorem T_pos (F : CNF m g) (h : 0 < m) : 0 < T F := by
  have v : (variables m g).length = m + (m+g) := by simp [variables]
  unfold T table
  cases e : variables m g with
  | nil => rw [e,List.length_nil] at v; omega
  | cons i is => simp only [List.map_cons,List.cons_append,Column.numeral,testPair]; omega

theorem K_bits {F : CNF m g} (s : Short F) : K F < 2 ^ (4 * (m + (m+g) + F.length)) := by
  rw [K_decimal,←column_count F]
  exact Column.size _ _ (fun c hc => Nat.le_trans (Column.value_bound _ c) ((good s) c hc).2)

theorem weight_bits {F : CNF m g} (s : Short F) (i : Low m (Aux g F.length)) :
    weight F i < 2 ^ (4 * (m + (m+g) + F.length)) := by
  rw [←column_count F]
  exact Column.coeff_size _ _ (good s)

end Bloom.Digits
