module

public import ConvexUnfolding.Formula.CountingPadding

/-!
# One-radix separator padding with no added balancing atom

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

For old positive weights of total `3*T`, emit `(Q*4^i,w_i,2*Q*4^i)`.
The new target is `T+Q*sum_i 4^i`. Reducing modulo `Q` recovers the
original target; each base-four digit then forces the outer selectors to
`true,false`. This is an actual indexed Boolean-list solution bijection.
No geometric exterior multiplicity or serialized running time is assumed.
-/

@[expose] public section

namespace ConvexUnfolding.CountingSimplePadding

open Complexity.SAT ConvexUnfolding.Radix ConvexUnfolding.SATEncoding
  ConvexUnfolding.SATWeights ConvexUnfolding.CountingSource
  ConvexUnfolding.CountingPadding

/-- All-one base-four columns, least significant first. -/
def ones4 (n : Nat) : Nat := value 4 (List.replicate n 1)

theorem ones4_zero : ones4 0=0 := rfl
theorem ones4_succ (n : Nat) : ones4 (n+1)=1+4*ones4 n := by
  simp [ones4,value,List.replicate_succ]

/-- Geometric-series identity without natural-number division. -/
theorem ones4_identity (n : Nat) : 3*ones4 n+1=4^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ones4_succ,Nat.pow_succ]; omega

/-- The two outer Boolean selectors occupy one carry-free base-four digit. -/
def columnDigit (row : SelectionTriple) : Nat := row.high.toNat+2*row.low.toNat
def columns (rows : List SelectionTriple) : Nat := value 4 (rows.map columnDigit)

theorem columnDigit_lt_four (row : SelectionTriple) : columnDigit row<4 := by
  cases row with
  | mk h m l => cases h <;> cases l <;> simp [columnDigit]

theorem columns_nil : columns []=0 := rfl
theorem columns_cons (row : SelectionTriple) (rows : List SelectionTriple) :
    columns (row::rows)=columnDigit row+4*columns rows := rfl

/-- The unique two Boolean digits representing one are `true,false`. -/
theorem columnDigit_one (row : SelectionTriple) (h : columnDigit row=1) :
    row=forcedRow row.middle := by
  cases row with
  | mk a b c => cases a <;> cases c <;> simp_all [columnDigit,forcedRow]

/-- Equality with the all-one target forces the whole literal row list. -/
theorem columns_forced (rows : List SelectionTriple)
    (h : columns rows=ones4 rows.length) : rows=forcedRows (middleBits rows) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have he : columnDigit row+4*columns rows=1+4*ones4 rows.length := by
      simpa [columns_cons,ones4_succ] using h
    obtain ⟨hh,ht⟩ := digit_tail_unique (columnDigit_lt_four row) (by decide : 1<4) he
    have hr := columnDigit_one row hh
    have hrows := ih ht
    change row::rows=forcedRow row.middle::forcedRows (middleBits rows)
    exact (congrArg (fun r => r::rows) hr).trans
      (congrArg (fun rs => forcedRow row.middle::rs) hrows)

theorem columns_forcedRows (bs : List Bool) : columns (forcedRows bs)=ones4 bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change columnDigit (forcedRow b)+4*columns (forcedRows bs)=ones4 (bs.length+1)
    rw [ih,ones4_succ]
    rfl

/-- Emit the literal triples, multiplying the private column by four each time. -/
def triples (Q k : Nat) : List Nat → List Nat
  | [] => []
  | w::ws => Q*k::w::(2*Q*k)::triples Q (4*k) ws

theorem triples_length (Q k : Nat) (ws : List Nat) :
    (triples Q k ws).length=3*ws.length := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih => simp [triples,ih]; omega

theorem choose_triples (Q k : Nat) (ws : List Nat) (rows : List SelectionTriple)
    (hlen : rows.length=ws.length) :
    choose (triples Q k ws) (flatten rows)=
      choose ws (middleBits rows)+Q*k*columns rows := by
  induction ws generalizing k rows with
  | nil =>
    have hr : rows=[] := List.eq_nil_of_length_eq_zero hlen
    simp [hr,triples,choose,flatten,columns_nil]
  | cons w ws ih =>
    cases rows with
    | nil => simp at hlen
    | cons row rows =>
      have ht : rows.length=ws.length := by simpa using hlen
      simp only [triples,flatten,choose,middleBits,List.map_cons,columns_cons,
        ih (4*k) rows ht,columnDigit]
      grind

theorem triples_sum (Q k : Nat) (ws : List Nat) :
    (triples Q k ws).sum=ws.sum+3*Q*k*ones4 ws.length := by
  induction ws generalizing k with
  | nil => simp [triples,ones4,value]
  | cons w ws ih =>
    simp only [triples,List.sum_cons,List.length_cons,ones4_succ,ih]
    grind

theorem triples_positive (Q k : Nat) (ws : List Nat) (hQ : 0<Q) (hk : 0<k)
    (hw : ∀w∈ws,0<w) : ∀w∈triples Q k ws,0<w := by
  induction ws generalizing k with
  | nil => simp [triples]
  | cons w ws ih =>
    have hw0 := hw w (by simp)
    have hws : ∀w∈ws,0<w := by intro x hx; exact hw x (by simp [hx])
    have hp := Nat.mul_pos hQ hk
    have htwo := Nat.mul_pos (by decide : 0<2) hp
    have hfour := Nat.mul_pos (by decide : 0<4) hk
    have ht := ih (4*k) hfour hws
    simpa [triples,List.mem_cons,Nat.mul_assoc] using
      (show ∀x, x=Q*k ∨ x=w ∨ x=2*(Q*k) ∨ x∈triples Q (4*k) ws → 0<x from
        fun x hx => by rcases hx with h|h|h|h <;> subst_vars <;> first | assumption | exact ht x h)

/-- The actual no-balancer padding. Old weights keep their original magnitudes. -/
def paddedWeights (ws : List Nat) (Q : Nat) : List Nat := triples Q 1 ws
def paddedTarget (ws : List Nat) (T Q : Nat) : Nat := T+Q*ones4 ws.length

theorem paddedWeights_length (ws : List Nat) (Q : Nat) :
    (paddedWeights ws Q).length=3*ws.length := triples_length Q 1 ws

theorem paddedWeights_total (ws : List Nat) (T Q : Nat) (hsum : ws.sum=3*T) :
    (paddedWeights ws Q).sum=3*paddedTarget ws T Q := by
  simp [paddedWeights,triples_sum,paddedTarget,hsum,Nat.mul_add,Nat.mul_assoc]

theorem paddedWeights_positive (ws : List Nat) (Q : Nat) (hQ : 0<Q)
    (hw : ∀w∈ws,0<w) : ∀w∈paddedWeights ws Q,0<w :=
  triples_positive Q 1 ws hQ (by decide) hw

theorem paddedTarget_positive (ws : List Nat) (T Q : Nat) (hT : 0<T) :
    0<paddedTarget ws T Q := by unfold paddedTarget; omega

/-- A low sum below `Q` cannot carry into the high base-four columns. -/
theorem mixed_radix_unique (Q selected high T allHigh : Nat)
    (hs : selected<Q) (hT : T<Q)
    (he : selected+Q*high=T+Q*allHigh) : selected=T ∧ high=allHigh :=
  digit_tail_unique hs hT he

/-- Every target selector forces every A true and every B false. -/
theorem target_triples_forced (ws : List Nat) (T Q : Nat) (rows : List SelectionTriple)
    (hlen : rows.length=ws.length) (hQ : 3*T<Q) (hsum : ws.sum=3*T)
    (hs : choose (paddedWeights ws Q) (flatten rows)=paddedTarget ws T Q) :
    choose ws (middleBits rows)=T ∧ rows=forcedRows (middleBits rows) := by
  have hd := choose_triples Q 1 ws rows hlen
  have he : choose ws (middleBits rows)+Q*columns rows=T+Q*ones4 ws.length := by
    simpa [paddedWeights,paddedTarget] using hd.symm.trans hs
  have hlow := choose_le_sum ws (middleBits rows)
  obtain ⟨hm,hcolumns⟩ := mixed_radix_unique Q (choose ws (middleBits rows))
    (columns rows) T (ones4 ws.length) (by omega) (by omega) he
  exact ⟨hm,columns_forced rows (by simpa [hlen] using hcolumns)⟩

/-- Surround each old selector by true and false, with no appended triple. -/
def liftBits (bs : List Bool) : List Bool := flatten (forcedRows bs)

theorem liftBits_nil : liftBits []=[] := rfl
theorem liftBits_cons (b : Bool) (bs : List Bool) :
    liftBits (b::bs)=true::b::false::liftBits bs := rfl
theorem liftBits_length (bs : List Bool) : (liftBits bs).length=3*bs.length := by
  simp [liftBits,flatten_length,forcedRows]

theorem target_solution_representation (ws : List Nat) (T Q : Nat)
    (hQ : 3*T<Q) (hsum : ws.sum=3*T) (bits : List Bool)
    (hlen : bits.length=(paddedWeights ws Q).length)
    (hs : choose (paddedWeights ws Q) bits=paddedTarget ws T Q) :
    ∃bs : List Bool, bs.length=ws.length ∧ choose ws bs=T ∧ bits=liftBits bs := by
  obtain ⟨rows,hrows,hflat⟩ := group_triples (hlen.trans (paddedWeights_length ws Q))
  obtain ⟨hm,hforced⟩ := target_triples_forced ws T Q rows hrows hQ hsum (by simpa [hflat] using hs)
  refine ⟨middleBits rows,by simpa [middleBits] using hrows,hm,?_⟩
  exact hflat.symm.trans (congrArg flatten hforced)

theorem liftBits_weight (ws : List Nat) (T Q : Nat) (bs : List Bool)
    (hlen : bs.length=ws.length) (hs : choose ws bs=T) :
    choose (paddedWeights ws Q) (liftBits bs)=paddedTarget ws T Q := by
  unfold paddedWeights liftBits
  rw [choose_triples _ _ _ _ (by simp [forcedRows,hlen]),middle_forcedRows,columns_forcedRows,hs]
  simp [paddedTarget,hlen]

/-- Read every middle selector, preserving the original index order. -/
def recover : List Bool → List Bool
  | _::b::_::rest => b::recover rest
  | _ => []

theorem recover_liftBits (bs : List Bool) : recover (liftBits bs)=bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [liftBits_cons,recover,ih]

/-- Explicit forward and inverse maps between actual indexed subset witnesses. -/
def padding_bijection (ws : List Nat) (T Q : Nat)
    (hQ : 3*T<Q) (hsum : ws.sum=3*T) :
    SolutionBijection (IndexedSubsetSolution ws T)
      (IndexedSubsetSolution (paddedWeights ws Q) (paddedTarget ws T Q)) := by
  let forward : IndexedSubsetSolution ws T →
      IndexedSubsetSolution (paddedWeights ws Q) (paddedTarget ws T Q) :=
    fun a => ⟨liftBits a.val,by rw [liftBits_length,paddedWeights_length,a.property.1],
      liftBits_weight ws T Q a.val a.property.1 a.property.2⟩
  have hback : ∀b : IndexedSubsetSolution (paddedWeights ws Q) (paddedTarget ws T Q),
      (recover b.val).length=ws.length ∧ choose ws (recover b.val)=T ∧
      liftBits (recover b.val)=b.val := by
    intro b
    obtain ⟨a,ha,hs,he⟩ := target_solution_representation ws T Q hQ hsum
      b.val b.property.1 b.property.2
    rw [he,recover_liftBits]
    exact ⟨ha,hs,rfl⟩
  let backward : IndexedSubsetSolution (paddedWeights ws Q) (paddedTarget ws T Q) →
      IndexedSubsetSolution ws T := fun b => ⟨recover b.val,(hback b).1,(hback b).2.1⟩
  refine ⟨forward,backward,?_,?_⟩
  · intro a
    apply Subtype.ext
    exact recover_liftBits a.val
  · intro b
    apply Subtype.ext
    exact (hback b).2.2

/-- The owner word contains exactly one literal `[0,x,1]` block per old bit. -/
def ownerTriples : List Nat → List Nat
  | [] => []
  | x::xs => 0::x::1::ownerTriples xs

theorem owners_liftBits (bs : List Bool) : owners (liftBits bs)=ownerTriples (owners bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simpa [owners,owner,liftBits_cons,ownerTriples] using congrArg (fun xs => 0::owner b::1::xs) ih

theorem target_owner_word (ws : List Nat) (T Q : Nat) (hQ : 3*T<Q) (hsum : ws.sum=3*T)
    (b : IndexedSubsetSolution (paddedWeights ws Q) (paddedTarget ws T Q)) :
    owners b.val=ownerTriples (owners (recover b.val)) := by
  obtain ⟨a,_,_,he⟩ := target_solution_representation ws T Q hQ hsum b.val b.property.1 b.property.2
  rw [he,recover_liftBits,owners_liftBits]

/-- The default radix agrees with the former explicit power convention. -/
def defaultRadix (ws : List Nat) : Nat := 4^(ws.length+1)

theorem defaultRadix_large (ws : List Nat) (T : Nat) (hT : T<4^ws.length) :
    3*T<defaultRadix ws := CountingPadding.defaultRadix_large ws T hT

theorem defaultRadix_binary_power (ws : List Nat) :
    defaultRadix ws=2^(2*(ws.length+1)) := CountingPadding.defaultRadix_binary_power ws

/-- A positive balanced target forces at least one old weight. -/
theorem source_length_positive (ws : List Nat) (T : Nat) (hT : 0<T) (hsum : ws.sum=3*T) :
    0<ws.length := by
  cases ws with
  | nil => simp at hsum; omega
  | cons w ws => simp

/-- The default output obeys the same target-size contract, with only `3*n`
weights. In fact its full total is already below `4^(3*n)`. -/
theorem default_total_lt_four_pow (ws : List Nat) (T : Nat)
    (hn : 0<ws.length) (hT : T<4^ws.length) :
    3*paddedTarget ws T (defaultRadix ws)<4^(3*ws.length) := by
  have hseries := ones4_identity ws.length
  have hQ : defaultRadix ws=4*4^ws.length := by simp [defaultRadix,Nat.pow_succ,Nat.mul_comm]
  have hT3 := Nat.mul_lt_mul_of_pos_left hT (by decide : 0<3)
  have hp : 4^(2*ws.length+1)=4*(4^ws.length*4^ws.length) := by
    rw [Nat.pow_succ]
    have hh : 2*ws.length=ws.length+ws.length := by omega
    rw [hh,Nat.pow_add]
    omega
  have he : 3*paddedTarget ws T (defaultRadix ws)+defaultRadix ws=
      3*T+4^(2*ws.length+1) := by
    rw [paddedTarget,hQ,hp]
    have hm := congrArg (fun x => (4*4^ws.length)*x) hseries
    grind
  have hstrict : 3*paddedTarget ws T (defaultRadix ws)<4^(2*ws.length+1) := by omega
  have hle : 4^(2*ws.length+1)≤4^(3*ws.length) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.lt_of_lt_of_le hstrict hle

theorem default_padding_contract (ws : List Nat) (T : Nat)
    (hw : ∀w∈ws,0<w) (hsum : ws.sum=3*T) (hT : 0<T) (hbound : T<4^ws.length) :
    3≤(paddedWeights ws (defaultRadix ws)).length ∧
    (∀w∈paddedWeights ws (defaultRadix ws),0<w) ∧
    (paddedWeights ws (defaultRadix ws)).sum=3*paddedTarget ws T (defaultRadix ws) ∧
    0<paddedTarget ws T (defaultRadix ws) ∧
    paddedTarget ws T (defaultRadix ws)<4^(paddedWeights ws (defaultRadix ws)).length := by
  have hQ := defaultRadix_large ws T hbound
  have hn := source_length_positive ws T hT hsum
  have ht := default_total_lt_four_pow ws T hn hbound
  refine ⟨?_,paddedWeights_positive ws _ (by omega) hw,paddedWeights_total ws T _ hsum,
    paddedTarget_positive ws T _ hT,?_⟩
  · rw [paddedWeights_length]; omega
  · rw [paddedWeights_length]; omega

theorem member_le_sum (ws : List Nat) (w : Nat) (hw : w∈ws) : w≤ws.sum := by
  induction ws with
  | nil => simp at hw
  | cons x xs ih =>
    rcases List.mem_cons.mp hw with he|ht
    · subst w; simp
    · have hh := ih ht; simp only [List.sum_cons]; omega

/-- This stronger separation property is available for any admissible Q. -/
theorem separators_dominate_old (ws : List Nat) (T Q : Nat)
    (hsum : ws.sum=3*T) (hQ : 3*T<Q) (w : Nat) (hw : w∈ws) (i : Nat) :
    w<Q*4^i ∧ w<2*Q*4^i := by
  have hmember := member_le_sum ws w hw
  have hpow : 0<4^i := Nat.pow_pos (by decide : 0<4)
  have hmult := Nat.mul_le_mul_left Q (show 1≤4^i by omega)
  have hbase : w<Q*4^i := by simp only [Nat.mul_one] at hmult; omega
  constructor
  · exact hbase
  · rw [Nat.mul_assoc]; omega

/-- Default separator padding following the actual full-CNF scalar compiler. -/
def separatedWeights (n : Nat) (f : CNF) : List Nat :=
  paddedWeights (CountingCNF.balancedWeights n f) (defaultRadix (CountingCNF.balancedWeights n f))
def separatedTarget (n : Nat) (f : CNF) : Nat :=
  paddedTarget (CountingCNF.balancedWeights n f) (CountingCNF.balancedTarget n f)
    (defaultRadix (CountingCNF.balancedWeights n f))

theorem separated_contract (n : Nat) (f : CNF) (hc : Covers (List.range n) f) :
    3≤(separatedWeights n f).length ∧ (∀w∈separatedWeights n f,0<w) ∧
    (separatedWeights n f).sum=3*separatedTarget n f ∧
    0<separatedTarget n f ∧ separatedTarget n f<4^(separatedWeights n f).length := by
  obtain ⟨_,hw,hs,hT,hbound⟩ := CountingCNF.balancedWeights_contract n f hc
  exact default_padding_contract _ _ hw hs hT hbound

/-- Full finite CNF assignments correspond bijectively to the final separated
indexed subset solutions. This theorem contains no geometric multiplicity premise. -/
theorem full_cnf_separated_bijection (n : Nat) (f : CNF) (hc : Covers (List.range n) f) :
    Nonempty (SolutionBijection (FiniteSatSolution n f)
      (IndexedSubsetSolution (separatedWeights n f) (separatedTarget n f))) := by
  obtain ⟨ab⟩ := CountingCNF.full_cnf_balanced_bijection n f hc
  obtain ⟨_,_,hs,_,hbound⟩ := CountingCNF.balancedWeights_contract n f hc
  exact ⟨ab.comp (padding_bijection _ _ _ (defaultRadix_large _ _ hbound) hs)⟩

theorem simple_parameter_binding :
    paddedWeights [1,2,6] 16=[16,1,32,64,2,128,256,6,512] ∧
    paddedTarget [1,2,6] 3 16=339 := by decide +kernel

theorem simple_default_binding : defaultRadix [1,2,6]=256 ∧
    paddedWeights [1,2,6] (defaultRadix [1,2,6])=
      [256,1,512,1024,2,2048,4096,6,8192] ∧
    paddedTarget [1,2,6] 3 (defaultRadix [1,2,6])=5379 := by decide +kernel

theorem simple_selector_owner_binding :
    liftBits [true,true,false]=[true,true,false,true,true,false,true,false,false] ∧
    recover (liftBits [true,true,false])=[true,true,false] ∧
    owners (liftBits [true,true,false])=[0,0,1,0,0,1,0,1,1] := by decide +kernel

end ConvexUnfolding.CountingSimplePadding
