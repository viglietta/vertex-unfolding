module

public import ConvexUnfolding.Formula.CountingCNF

/-!
# Explicit separator padding for indexed subset solutions

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The constructor emits literal high/old/low triples and one final balancing
triple. A two-level mixed-radix argument forces every high selector true and
every low and balancing selector false. The resulting indexed-subset bijection
does not assume or assert any geometric cut-forest multiplicity.
-/

@[expose] public section

namespace ConvexUnfolding.CountingPadding

open Complexity.SAT ConvexUnfolding.Radix ConvexUnfolding.SATEncoding
  ConvexUnfolding.SATWeights ConvexUnfolding.CountingSource

/-- Ordinary binary value of a least-significant-bit-first Boolean list. -/
def binary (bits : List Bool) : Nat := value 2 (bits.map Bool.toNat)

/-- The all-ones value in a specified number of binary columns. -/
def full (k : Nat) : Nat := value 2 (List.replicate k 1)

theorem binary_nil : binary []=0 := rfl
theorem binary_cons (b : Bool) (bs : List Bool) : binary (b::bs)=b.toNat+2*binary bs := rfl
theorem full_zero : full 0=0 := rfl
theorem full_succ (k : Nat) : full (k+1)=1+2*full k := by
  simp [full,value,List.replicate_succ]

theorem full_add_one (k : Nat) : full k+1=2^k := by
  induction k with
  | zero => simp [full,value]
  | succ k ih => rw [full_succ,Nat.pow_succ]; omega

theorem full_succ_positive (k : Nat) : 0<full (k+1) := by rw [full_succ]; omega

theorem binary_digits_bounded (bs : List Bool) : Bounded 2 (bs.map Bool.toNat) := by
  intro d hd
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hd
  cases b <;> decide

theorem binary_lt_pow (bs : List Bool) : binary bs<2^bs.length := by
  simpa [binary] using value_lt_pow (by decide : 0<2) (bs.map Bool.toNat) (binary_digits_bounded bs)

theorem binary_false (k : Nat) : binary (List.replicate k false)=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,binary_cons,ih]

theorem binary_true (k : Nat) : binary (List.replicate k true)=full k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,binary_cons,full_succ,ih]

theorem binary_injective (a b : List Bool) (hlen : a.length=b.length)
    (hval : binary a=binary b) : a=b := by
  have hm : a.map Bool.toNat=b.map Bool.toNat :=
    value_injective_of_bounded (by simpa using hlen) (binary_digits_bounded a)
      (binary_digits_bounded b) hval
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have hp := List.cons.inj hm
      have hxy : x=y := by cases x <;> cases y <;> simp_all
      have ht : xs=ys := ih ys (by simpa using hlen)
        (by simpa [binary] using congrArg (value 2) hp.2) hp.2
      rw [hxy,ht]

/-- A low digit and an intermediate digit cannot carry into the high columns
when both are below their respective radices. -/
theorem mixed_radix_unique (M Q low selected high T allHigh : Nat)
    (hM : 0<M) (hlow : low<M) (hselected : selected<Q) (hT : T<Q)
    (he : M*Q*high+M*selected+low=M*T+M*Q*allHigh) :
    low=0 ∧ selected=T ∧ high=allHigh := by
  have h1 : low+M*(selected+Q*high)=0+M*(T+Q*allHigh) := by
    simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_assoc] using he
  obtain ⟨hlo,hrest⟩ := digit_tail_unique hlow hM h1
  obtain ⟨hs,hh⟩ := digit_tail_unique hselected hT hrest
  exact ⟨hlo,hs,hh⟩

/-- The three literal selectors of a padded row, retaining their index order. -/
structure SelectionTriple where
  high : Bool
  middle : Bool
  low : Bool
deriving DecidableEq, Repr

def highBits (bs : List SelectionTriple) : List Bool := bs.map SelectionTriple.high
def middleBits (bs : List SelectionTriple) : List Bool := bs.map SelectionTriple.middle
def lowBits (bs : List SelectionTriple) : List Bool := bs.map SelectionTriple.low

def flatten : List SelectionTriple → List Bool
  | [] => []
  | b::bs => b.high::b.middle::b.low::flatten bs

theorem flatten_length (bs : List SelectionTriple) : (flatten bs).length=3*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [flatten,ih]; omega

theorem flatten_append (a b : List SelectionTriple) : flatten (a++b)=flatten a++flatten b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [flatten,ih]

theorem group_triples {k : Nat} {bits : List Bool} (hlen : bits.length=3*k) :
    ∃bs : List SelectionTriple, bs.length=k ∧ flatten bs=bits := by
  induction k generalizing bits with
  | zero =>
    have h : bits=[] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    exact ⟨[],rfl,by simp [flatten,h]⟩
  | succ k ih =>
    cases bits with
    | nil => simp at hlen
    | cons a bits =>
      cases bits with
      | nil => simp at hlen; omega
      | cons b bits =>
        cases bits with
        | nil => simp at hlen; omega
        | cons c bits =>
          have ht : bits.length=3*k := by simp at hlen; omega
          obtain ⟨bs,hbs,he⟩ := ih ht
          exact ⟨⟨a,b,c⟩::bs,by simp [hbs],by simp [flatten,he]⟩

/-- Emit the actual triples `(H*k, middle, k)` while doubling the private column. -/
def triples (H k : Nat) : List Nat → List Nat
  | [] => []
  | w::ws => H*k::w::k::triples H (2*k) ws

theorem triples_length (H k : Nat) (ws : List Nat) : (triples H k ws).length=3*ws.length := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih => simp [triples,ih]; omega

theorem choose_scale (M : Nat) (ws : List Nat) (bs : List Bool) :
    choose (ws.map (fun w => M*w)) bs=M*choose ws bs := by
  induction ws generalizing bs with
  | nil => simp [choose]
  | cons w ws ih =>
    cases bs with
    | nil => simp [choose]
    | cons b bs => simp [choose,ih,Nat.mul_add,Nat.mul_left_comm]

theorem choose_le_sum (ws : List Nat) (bs : List Bool) : choose ws bs≤ws.sum := by
  induction ws generalizing bs with
  | nil => simp [choose]
  | cons w ws ih =>
    cases bs with
    | nil => simp [choose]
    | cons b bs =>
      have hh := ih bs
      cases b <;> simp [choose] <;> omega

/-- Exact separation of the selected high columns, arbitrary middle weights,
and low columns. The theorem concerns the literal flattened Boolean witness. -/
theorem choose_triples (H k : Nat) (ws : List Nat) (bs : List SelectionTriple)
    (hlen : bs.length=ws.length) :
    choose (triples H k ws) (flatten bs)=
      H*k*binary (highBits bs)+choose ws (middleBits bs)+k*binary (lowBits bs) := by
  induction ws generalizing k bs with
  | nil =>
    have hb : bs=[] := List.eq_nil_of_length_eq_zero hlen
    simp [hb,triples,flatten,highBits,lowBits,binary,choose,value]
  | cons w ws ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have ht : bs.length=ws.length := by simpa using hlen
      simp only [triples,flatten,choose,highBits,middleBits,lowBits,List.map_cons,binary_cons,
        ih (2*k) bs ht]
      grind

theorem triples_sum (H k : Nat) (ws : List Nat) :
    (triples H k ws).sum=H*k*full ws.length+ws.sum+k*full ws.length := by
  induction ws generalizing k with
  | nil => simp [triples,full,value]
  | cons w ws ih =>
    simp only [triples,List.sum_cons,List.length_cons,full_succ,ih]
    grind

theorem scale_sum (M : Nat) (ws : List Nat) :
    (ws.map (fun w => M*w)).sum=M*ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [ih,Nat.mul_add]

/-- The low-column radix and sum of all private low bits. -/
def scale (ws : List Nat) : Nat := 2^(ws.length+1)
def lowTotal (ws : List Nat) : Nat := full (ws.length+1)
def highTotal (ws : List Nat) (Q : Nat) : Nat := scale ws*Q*lowTotal ws
def balancer (ws : List Nat) (Q : Nat) : Nat := 2*highTotal ws Q-lowTotal ws
def paddedTarget (ws : List Nat) (T Q : Nat) : Nat := scale ws*T+highTotal ws Q

/-- Exact order `(A_i,M*w_i,B_i)` followed by `(A_n,D',B_n)`. -/
def paddedWeights (ws : List Nat) (Q : Nat) : List Nat :=
  triples (scale ws*Q) 1 (ws.map (fun w => scale ws*w) ++ [balancer ws Q])

theorem lowTotal_scale (ws : List Nat) : lowTotal ws+1=scale ws := full_add_one (ws.length+1)
theorem lowTotal_positive (ws : List Nat) : 0<lowTotal ws := full_succ_positive ws.length
theorem scale_positive (ws : List Nat) : 0<scale ws := by
  have := lowTotal_scale ws
  omega

theorem paddedWeights_length (ws : List Nat) (Q : Nat) :
    (paddedWeights ws Q).length=3*(ws.length+1) := by
  simp [paddedWeights,triples_length]

/-- The private high total dominates both the new old-weight target and
the sum of all low columns. -/
theorem highTotal_large (ws : List Nat) (T Q : Nat) (hT : 0<T) (hQ : 3*T<Q) :
    lowTotal ws+scale ws*T<highTotal ws Q := by
  have hM := scale_positive ws
  have hB := lowTotal_positive ws
  have hBM : lowTotal ws<scale ws := by have := lowTotal_scale ws; omega
  have hMT : scale ws≤scale ws*T := by
    simpa using Nat.mul_le_mul_left (scale ws) (show 1≤T by omega)
  have hMQ : 3*(scale ws*T)<scale ws*Q := by
    have h := Nat.mul_lt_mul_of_pos_left hQ hM
    simpa [Nat.mul_assoc,Nat.mul_left_comm] using h
  have hA : scale ws*Q≤highTotal ws Q := by
    simpa [highTotal] using Nat.mul_le_mul_left (scale ws*Q) (show 1≤lowTotal ws by omega)
  omega

theorem balancer_add_low (ws : List Nat) (T Q : Nat) (hT : 0<T) (hQ : 3*T<Q) :
    balancer ws Q+lowTotal ws=2*highTotal ws Q := by
  have hh := highTotal_large ws T Q hT hQ
  exact Nat.sub_add_cancel (by omega)

/-- The final middle atom is larger than the entire target and is excluded. -/
theorem balancer_gt_target (ws : List Nat) (T Q : Nat) (hT : 0<T) (hQ : 3*T<Q) :
    paddedTarget ws T Q<balancer ws Q := by
  have hh := highTotal_large ws T Q hT hQ
  have he := balancer_add_low ws T Q hT hQ
  unfold paddedTarget
  omega

theorem triples_positive (H k : Nat) (ws : List Nat) (hH : 0<H) (hk : 0<k)
    (hw : ∀w∈ws, 0<w) : ∀w∈triples H k ws, 0<w := by
  induction ws generalizing k with
  | nil => intro w hm; simp [triples] at hm
  | cons w ws ih =>
    have htail : ∀v∈ws,0<v := by intro v hv; exact hw v (by simp [hv])
    intro v hv
    simp only [triples,List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | ht
    · exact Nat.mul_pos hH hk
    · exact hw v (by simp)
    · exact hk
    · exact ih (2*k) (Nat.mul_pos (by decide) hk) htail v ht

theorem paddedWeights_positive (ws : List Nat) (T Q : Nat) (hT : 0<T) (hQ : 3*T<Q)
    (hw : ∀w∈ws, 0<w) : ∀w∈paddedWeights ws Q, 0<w := by
  apply triples_positive _ 1 _ (Nat.mul_pos (scale_positive ws) (by omega)) (by decide)
  intro w hm
  rcases List.mem_append.mp hm with h | h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact Nat.mul_pos (scale_positive ws) (hw v hv)
  · have he : w=balancer ws Q := by simpa using h
    have hh := balancer_gt_target ws T Q hT hQ
    omega

/-- Literal sum of every emitted scalar atom is exactly three times the new target. -/
theorem paddedWeights_total (ws : List Nat) (T Q : Nat) (hT : 0<T) (hQ : 3*T<Q)
    (hsum : ws.sum=3*T) : (paddedWeights ws Q).sum=3*paddedTarget ws T Q := by
  have hd := balancer_add_low ws T Q hT hQ
  rw [paddedWeights,triples_sum]
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil,
    List.sum_append,scale_sum,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add,
    Nat.mul_one,Nat.one_mul,hsum]
  change scale ws*Q*lowTotal ws+(scale ws*(3*T)+balancer ws Q)+lowTotal ws=_
  unfold paddedTarget at *
  unfold highTotal at *
  grind

theorem paddedTarget_positive (ws : List Nat) (T Q : Nat) (hT : 0<T) :
    0<paddedTarget ws T Q := by
  have hp := Nat.mul_pos (scale_positive ws) hT
  unfold paddedTarget
  omega

theorem scale_square (ws : List Nat) : scale ws*scale ws=4^(ws.length+1) := by
  unfold scale
  rw [← Nat.mul_pow]

/-- Before using any exponent upper bound, the target is below `Q*M²`. -/
theorem paddedTarget_lt_radix_square (ws : List Nat) (T Q : Nat) (hTQ : T<Q) :
    paddedTarget ws T Q<Q*(scale ws*scale ws) := by
  have hB := lowTotal_scale ws
  have hinner : T+Q*lowTotal ws<Q*scale ws := by rw [← hB,Nat.mul_add]; omega
  have h := Nat.mul_lt_mul_of_pos_left hinner (scale_positive ws)
  simpa [paddedTarget,highTotal,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm] using h

/-- The exact source-size contract for every admissible auxiliary radix. -/
theorem paddedTarget_lt_four_pow (ws : List Nat) (T Q : Nat) (hQ : 3*T<Q)
    (hQupper : Q≤4^(ws.length+1)) : paddedTarget ws T Q<4^(paddedWeights ws Q).length := by
  have h := paddedTarget_lt_radix_square ws T Q (by omega)
  have hbound : Q*(scale ws*scale ws)≤4^(3*(ws.length+1)) := by
    rw [scale_square]
    calc
      Q*4^(ws.length+1)≤4^(ws.length+1)*4^(ws.length+1) :=
        Nat.mul_le_mul_right _ hQupper
      _ =4^((ws.length+1)+(ws.length+1)) := (Nat.pow_add ..).symm
      _ ≤4^(3*(ws.length+1)) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [paddedWeights_length]
  exact Nat.lt_of_lt_of_le h hbound

/-- A simple explicit radix; no bit-length operation is needed by this default. -/
def defaultRadix (ws : List Nat) : Nat := 4^(ws.length+1)

theorem defaultRadix_large (ws : List Nat) (T : Nat) (hT : T<4^ws.length) :
    3*T<defaultRadix ws := by
  have h := Nat.mul_lt_mul_of_pos_left hT (by decide : 0<3)
  have hle := Nat.mul_le_mul_right (4^ws.length) (show 3≤4 by decide)
  have hh := Nat.lt_of_lt_of_le h hle
  simpa [defaultRadix,Nat.pow_succ,Nat.mul_comm] using hh

/-- The default is exactly the binary power with exponent `2*(n+1)`. -/
theorem defaultRadix_binary_power (ws : List Nat) :
    defaultRadix ws=2^(2*(ws.length+1)) := by
  unfold defaultRadix
  rw [Nat.pow_mul]

/-- Every proved source instance remains positive, balanced and within the
same target-size contract after the explicit default separator padding. -/
theorem default_padding_contract (ws : List Nat) (T : Nat)
    (hw : ∀w∈ws, 0<w) (hsum : ws.sum=3*T) (hT : 0<T) (hbound : T<4^ws.length) :
    3≤(paddedWeights ws (defaultRadix ws)).length ∧
    (∀w∈paddedWeights ws (defaultRadix ws),0<w) ∧
    (paddedWeights ws (defaultRadix ws)).sum=3*paddedTarget ws T (defaultRadix ws) ∧
    0<paddedTarget ws T (defaultRadix ws) ∧
    paddedTarget ws T (defaultRadix ws)<4^(paddedWeights ws (defaultRadix ws)).length := by
  have hQ := defaultRadix_large ws T hbound
  refine ⟨?_,paddedWeights_positive ws T _ hT hQ hw,paddedWeights_total ws T _ hT hQ hsum,
    paddedTarget_positive ws T _ hT,paddedTarget_lt_four_pow ws T _ hQ (Nat.le_refl _)⟩
  rw [paddedWeights_length]
  omega

/-- The forced high/low selectors around one old selector. -/
def forcedRow (b : Bool) : SelectionTriple := ⟨true,b,false⟩
def forcedRows (bs : List Bool) : List SelectionTriple := bs.map forcedRow

/-- The actual forward Boolean-list map, including the final excluded balancer. -/
def liftBits (bs : List Bool) : List Bool := flatten (forcedRows (bs++[false]))

theorem liftBits_nil : liftBits []=[true,false,false] := rfl
theorem liftBits_cons (b : Bool) (bs : List Bool) :
    liftBits (b::bs)=true::b::false::liftBits bs := rfl

theorem liftBits_length (bs : List Bool) : (liftBits bs).length=3*(bs.length+1) := by
  simp [liftBits,flatten_length,forcedRows]

theorem high_forcedRows (bs : List Bool) : highBits (forcedRows bs)=List.replicate bs.length true := by
  simp [highBits,forcedRows,Function.comp_def,forcedRow,List.map_const']

theorem middle_forcedRows (bs : List Bool) : middleBits (forcedRows bs)=bs := by
  simp [middleBits,forcedRows,Function.comp_def,forcedRow]

theorem low_forcedRows (bs : List Bool) : lowBits (forcedRows bs)=List.replicate bs.length false := by
  simp [lowBits,forcedRows,Function.comp_def,forcedRow,List.map_const']

/-- Fixed high and low columns force every row, leaving only its middle bit. -/
theorem rows_forced (bs : List SelectionTriple)
    (hh : highBits bs=List.replicate bs.length true)
    (hl : lowBits bs=List.replicate bs.length false) : bs=forcedRows (middleBits bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hh' : b.high=true ∧ highBits bs=List.replicate bs.length true := by
      simpa [highBits,List.replicate_succ] using hh
    have hl' : b.low=false ∧ lowBits bs=List.replicate bs.length false := by
      simpa [lowBits,List.replicate_succ] using hl
    have hb : b=forcedRow b.middle := by
      cases b with
      | mk h m l =>
        have hhe : h=true := hh'.1
        have hle : l=false := hl'.1
        subst h
        subst l
        rfl
    have ht := ih hh'.2 hl'.2
    change b::bs=forcedRow b.middle::forcedRows (middleBits bs)
    exact (congrArg (fun b' => b'::bs) hb).trans
      (congrArg (fun bs' => forcedRow b.middle::bs') ht)

/-- The four forced facts for every genuine target witness, stated for its
literal triples rather than an assumed compatible row selection. -/
theorem target_triples_forced (ws : List Nat) (T Q : Nat) (old : List SelectionTriple)
    (last : SelectionTriple) (hlen : old.length=ws.length)
    (hT : 0<T) (hQ : 3*T<Q) (hsum : ws.sum=3*T)
    (hs : choose (paddedWeights ws Q) (flatten (old++[last]))=paddedTarget ws T Q) :
    last.middle=false ∧ choose ws (middleBits old)=T ∧
    highBits (old++[last])=List.replicate (ws.length+1) true ∧
    lowBits (old++[last])=List.replicate (ws.length+1) false := by
  have hdecomp := choose_triples (scale ws*Q) 1
    (ws.map (fun w => scale ws*w) ++ [balancer ws Q]) (old++[last]) (by simp [hlen])
  have hmiddle :
      choose (ws.map (fun w => scale ws*w) ++ [balancer ws Q]) (middleBits (old++[last]))=
      scale ws*choose ws (middleBits old)+last.middle.toNat*balancer ws Q := by
    simp only [middleBits,List.map_append,List.map_cons,List.map_nil]
    rw [choose_append (by simpa using hlen),choose_scale]
    simp [choose]
  have he : scale ws*Q*binary (highBits (old++[last]))+
      (scale ws*choose ws (middleBits old)+last.middle.toNat*balancer ws Q)+
      binary (lowBits (old++[last]))=paddedTarget ws T Q := by
    rw [hmiddle] at hdecomp
    simpa only [Nat.mul_one,Nat.one_mul] using hdecomp.symm.trans hs
  have hlast : last.middle=false := by
    cases hb : last.middle with
    | false => rfl
    | true =>
      have hg := balancer_gt_target ws T Q hT hQ
      simp only [hb,Bool.toNat_true,Nat.one_mul] at he
      omega
  simp only [hlast,Bool.toNat_false,Nat.zero_mul,Nat.add_zero] at he
  have hlow : binary (lowBits (old++[last]))<scale ws := by
    simpa [lowBits,scale,hlen] using binary_lt_pow (lowBits (old++[last]))
  have hselected : choose ws (middleBits old)<Q := by
    have hh := choose_le_sum ws (middleBits old)
    omega
  have hmixed := mixed_radix_unique (scale ws) Q (binary (lowBits (old++[last])))
    (choose ws (middleBits old)) (binary (highBits (old++[last]))) T (lowTotal ws)
    (scale_positive ws) hlow hselected (by omega) (by simpa [paddedTarget,highTotal] using he)
  refine ⟨hlast,hmixed.2.1,?_,?_⟩
  · apply binary_injective _ _ (by simp [highBits,hlen])
    exact hmixed.2.2.trans (binary_true (ws.length+1)).symm
  · apply binary_injective _ _ (by simp [lowBits,hlen])
    exact hmixed.1.trans (binary_false (ws.length+1)).symm

/-- Every literal target selector list has exactly the forced-triple shape,
and its unforced middle bits solve the original scalar equation. -/
theorem target_solution_representation (ws : List Nat) (T Q : Nat)
    (hT : 0<T) (hQ : 3*T<Q) (hsum : ws.sum=3*T)
    (bits : List Bool) (hlen : bits.length=(paddedWeights ws Q).length)
    (hs : choose (paddedWeights ws Q) bits=paddedTarget ws T Q) :
    ∃bs : List Bool, bs.length=ws.length ∧ choose ws bs=T ∧ bits=liftBits bs := by
  obtain ⟨rows,hrows,hflat⟩ := group_triples (hlen.trans (paddedWeights_length ws Q))
  obtain ⟨old,tail,hold,htail,hparts⟩ := list_split hrows
  cases tail with
  | nil => simp at htail
  | cons last tail =>
    have ht : tail=[] := List.eq_nil_of_length_eq_zero (by simpa using htail)
    subst tail
    have hs' : choose (paddedWeights ws Q) (flatten (old++[last]))=paddedTarget ws T Q := by
      rw [← hparts,hflat]
      exact hs
    obtain ⟨hmid,hsource,hhigh,hlow⟩ := target_triples_forced ws T Q old last hold hT hQ hsum hs'
    have hforced : old++[last]=forcedRows (middleBits (old++[last])) :=
      rows_forced _ (by simpa [hold] using hhigh) (by simpa [hold] using hlow)
    refine ⟨middleBits old,by simpa [middleBits] using hold,hsource,?_⟩
    calc
      bits=flatten (old++[last]) := by rw [← hparts,hflat]
      _ =flatten (forcedRows (middleBits (old++[last]))) := congrArg flatten hforced
      _ =liftBits (middleBits old) := by simp [liftBits,middleBits,hmid]

/-- Every original selector has precisely the intended lifted scalar value. -/
theorem liftBits_weight (ws : List Nat) (T Q : Nat) (bs : List Bool)
    (hlen : bs.length=ws.length) (hs : choose ws bs=T) :
    choose (paddedWeights ws Q) (liftBits bs)=paddedTarget ws T Q := by
  unfold paddedWeights liftBits
  rw [choose_triples _ _ _ _ (by simp [forcedRows,hlen]),high_forcedRows,middle_forcedRows,
    low_forcedRows,binary_true,binary_false]
  rw [choose_append (by simpa using hlen),choose_scale,hs]
  simp [choose,hlen,paddedTarget,highTotal,lowTotal,Nat.add_comm]

/-- Read the old middle selectors, omitting the final balancing triple. -/
def recover : List Bool → List Bool
  | _::b::_::rest => if rest=[] then [] else b::recover rest
  | _ => []

theorem liftBits_ne_nil (bs : List Bool) : liftBits bs≠[] := by
  have hh := liftBits_length bs
  intro he
  simp [he] at hh

theorem recover_liftBits (bs : List Bool) : recover (liftBits bs)=bs := by
  induction bs with
  | nil => simp [liftBits_nil,recover]
  | cons b bs ih => simp [liftBits_cons,recover,liftBits_ne_nil,ih]

theorem liftBits_injective (a b : List Bool) (h : liftBits a=liftBits b) : a=b := by
  have hh := congrArg recover h
  simpa [recover_liftBits] using hh

/-- The actual Boolean-list separator padding is a two-sided solution
bijection. Equal numerical weights remain distinct indexed choices. -/
def padding_bijection (ws : List Nat) (T Q : Nat)
    (hT : 0<T) (hQ : 3*T<Q) (hsum : ws.sum=3*T) :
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
    obtain ⟨a,ha,hs,he⟩ := target_solution_representation ws T Q hT hQ hsum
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

/-- Owner zero denotes selection and owner one denotes exclusion. -/
def owner (b : Bool) : Nat := (!b).toNat
def owners (bs : List Bool) : List Nat := bs.map owner

/-- The literal forced owner word, with the last balancing triple included. -/
def ownerTriples : List Nat → List Nat
  | [] => [0,1,1]
  | x::xs => 0::x::1::ownerTriples xs

/-- Every old selector is surrounded by owners zero and one, and the last
triple is `[0,1,1]`. This statement is combinatorial, not geometric. -/
theorem owners_liftBits (bs : List Bool) : owners (liftBits bs)=ownerTriples (owners bs) := by
  induction bs with
  | nil => simp [liftBits_nil,owners,owner,ownerTriples]
  | cons b bs ih =>
    simpa [owners,owner,liftBits_cons,ownerTriples] using congrArg (fun xs => 0::owner b::1::xs) ih

/-- All accepted padded witnesses have the forced owner pattern, with the
original middle owners read by the deterministic inverse. -/
theorem target_owner_word (ws : List Nat) (T Q : Nat)
    (hT : 0<T) (hQ : 3*T<Q) (hsum : ws.sum=3*T)
    (b : IndexedSubsetSolution (paddedWeights ws Q) (paddedTarget ws T Q)) :
    owners b.val=ownerTriples (owners (recover b.val)) := by
  obtain ⟨a,_,_,he⟩ := target_solution_representation ws T Q hT hQ hsum b.val b.property.1 b.property.2
  rw [he,recover_liftBits,owners_liftBits]

/-- Explicit default separator padding after the full-CNF scalar construction. -/
def separatedWeights (n : Nat) (f : CNF) : List Nat :=
  paddedWeights (CountingCNF.balancedWeights n f) (defaultRadix (CountingCNF.balancedWeights n f))

def separatedTarget (n : Nat) (f : CNF) : Nat :=
  paddedTarget (CountingCNF.balancedWeights n f) (CountingCNF.balancedTarget n f)
    (defaultRadix (CountingCNF.balancedWeights n f))

/-- The final source-stage output still satisfies the original positive,
balanced and exponentially bounded target contract. -/
theorem separated_contract (n : Nat) (f : CNF) (hc : Covers (List.range n) f) :
    3≤(separatedWeights n f).length ∧ (∀w∈separatedWeights n f,0<w) ∧
    (separatedWeights n f).sum=3*separatedTarget n f ∧
    0<separatedTarget n f ∧ separatedTarget n f<4^(separatedWeights n f).length := by
  obtain ⟨_,hw,hs,hT,hbound⟩ := CountingCNF.balancedWeights_contract n f hc
  exact default_padding_contract _ _ hw hs hT hbound

/-- General finite CNF solutions are in bijection with the actual indexed
subset solutions after the complete scalar encoding and separator padding. -/
theorem full_cnf_separated_bijection (n : Nat) (f : CNF) (hc : Covers (List.range n) f) :
    Nonempty (SolutionBijection (FiniteSatSolution n f)
      (IndexedSubsetSolution (separatedWeights n f) (separatedTarget n f))) := by
  obtain ⟨ab⟩ := CountingCNF.full_cnf_balanced_bijection n f hc
  obtain ⟨_,_,hs,hT,hbound⟩ := CountingCNF.balancedWeights_contract n f hc
  exact ⟨ab.comp (padding_bijection _ _ _ hT (defaultRadix_large _ _ hbound) hs)⟩

/-- Exact agreement with the original bit-length-based Python padding on
the fixture whose old weights are `[1,2,6]` and whose target is three. -/
theorem parameter_padding_binding : scale [1,2,6]=16 ∧
    paddedWeights [1,2,6] 16=[256,16,1,512,32,2,1024,96,4,2048,7665,8] ∧
    paddedTarget [1,2,6] 3 16=3888 := by
  decide +kernel

/-- Exact fixture for the explicit nonminimal default exponent proved above. -/
theorem default_padding_binding : defaultRadix [1,2,6]=256 ∧
    paddedWeights [1,2,6] (defaultRadix [1,2,6])=
      [4096,16,1,8192,32,2,16384,96,4,32768,122865,8] ∧
    paddedTarget [1,2,6] 3 (defaultRadix [1,2,6])=61488 := by
  decide +kernel

/-- Kernel-reduced binding of the unique old selector, its literal lift, its
inverse, and the resulting owner word. -/
theorem selector_owner_binding :
    liftBits [true,true,false]=
      [true,true,false,true,true,false,true,false,false,true,false,false] ∧
    recover (liftBits [true,true,false])=[true,true,false] ∧
    owners (liftBits [true,true,false])=[0,0,1,0,0,1,0,1,1,0,1,1] := by
  decide +kernel

end ConvexUnfolding.CountingPadding
