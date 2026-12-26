module

public import ConvexUnfolding.Nets.Heights.SelectionPrograms

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Registered programs for the three baseline reliefs (`floor_sqrt`)

* `isqrtW`: a registered binary integer square root. It processes one digit per round of
  `iterateWith`, so `value (isqrtW m) = Nat.sqrt (value m)` (`isqrtW_value`), and it is `PolyTime`
  on all inputs (`isqrtW_polyTime`, with an explicit all-input quadratic state bound).
* `baselineW i`: from the binary word of `T`, the rational
  `floor_sqrt(factor_i * desired_i, 2048 + 8 bitlen T)`. `baselineW_represents` proves that it
  represents `ReliefSelection.baselineRelief i T` for every `T ≥ 1`. That is exactly the Python value:
  the floor `⌊q·4^p⌋` is computed from an unreduced representation `q = A/B`, and `floor_repr`
  proves it equal to Python's `(q.numerator << 2p) // q.denominator`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.ReliefSelection.Programs
open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredWordViews (tailWord tailWord_polyTime)
open ConvexUnfolding.SectionF.SignedRationalField (totalOf productOf lessOf totalOf_spec
  productOf_spec lessOf_spec totalOf_polyTime productOf_polyTime lessOf_polyTime total_value
  product_value total_length)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents)
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)
open ConvexUnfolding.SectionC.DyadicBounds (power)
open ConvexUnfolding.SectionC

/-! ### Registered integer square root -/

theorem tail_value (w : Word) : value (tailWord w)=value w/2 := by
  cases w with
  | nil => rfl
  | cons b bs => simp only [tailWord, List.tail, value, bit]; split <;> omega

def sP : Word → Word := firstWord
def eP : Word → Word := firstWord ∘ secondWord
def mP : Word → Word := secondWord ∘ secondWord
def cP : Word → Word := totalOf sP eP
/-- Next root candidate: keep `s` if `m < (s+e)^2`, else `s+e`. -/
def sNext : Word → Word := condWord (lessOf mP (productOf cP cP)) sP cP
/-- One digit of the binary square root. -/
def sqStep : Word → Word := pairWith sNext (pairWith (tailWord ∘ eP) mP)

theorem sqStep_polyTime : PolyTime sqStep := by
  have hs : PolyTime sP := firstWord_polyTime
  have he : PolyTime eP := PolyTime.comp firstWord_polyTime secondWord_polyTime
  have hm : PolyTime mP := PolyTime.comp secondWord_polyTime secondWord_polyTime
  have hc : PolyTime cP := totalOf_polyTime _ _ hs he
  exact pairWith_polyTime _ _ (condWord_polyTime _ _ _ (lessOf_polyTime _ _ hm
    (productOf_polyTime _ _ hc hc)) hs hc) (pairWith_polyTime _ _ (PolyTime.comp tailWord_polyTime he) hm)

theorem sqStep_pair (s e m : Word) : sqStep (pairWords s (pairWords e m))=
    pairWords (if value m<(value s+value e)*(value s+value e) then s else totalOf sP eP (pairWords s (pairWords e m)))
      (pairWords (tailWord e) m) := by
  simp only [sqStep, pairWith, sNext, condWord_spec, lessOf_spec, productOf_spec, product_value, cP,
    totalOf_spec, total_value, sP, eP, mP, Function.comp_apply, firstWord_pair, secondWord_pair]
  simp

theorem sNext_value (s e m : Word) :
    value (if value m<(value s+value e)*(value s+value e) then s else totalOf sP eP (pairWords s (pairWords e m)))=
    (if value m<(value s+value e)*(value s+value e) then value s else value s+value e) := by
  split
  · rfl
  · simp [totalOf_spec, total_value, sP, eP, firstWord_pair, secondWord_pair]

/-- After `j+1` steps from `e = 2^j` with `s^2 ≤ M < (s+2e)^2`, the root satisfies
`s^2 ≤ M < (s+1)^2`. -/
theorem sqrt_loop (j : Nat) : ∀ s e m : Word, value e=2^j → value s*value s≤value m →
    value m<(value s+2*value e)*(value s+2*value e) →
    ∃ s' e', iter sqStep (j+1) (pairWords s (pairWords e m))=pairWords s' (pairWords e' m) ∧
      value s'*value s'≤value m ∧ value m<(value s'+1)*(value s'+1) := by
  induction j with
  | zero =>
    intro s e m he h1 h2
    rw [iter_succ, iter_zero, sqStep_pair]
    refine ⟨_, _, rfl, ?_⟩
    rw [sNext_value]
    simp only [Nat.pow_zero] at he
    rw [he] at h2 ⊢
    split
    · exact ⟨h1, by omega⟩
    · constructor
      · omega
      · have : value s+1+1=value s+2*1 := by omega
        rw [this]; exact h2
  | succ j ih =>
    intro s e m he h1 h2
    rw [iter_succ, sqStep_pair]
    have ht : value (tailWord e)=2^j := by rw [tail_value, he, Nat.pow_succ]; omega
    apply ih _ _ m ht
    · rw [sNext_value]; split
      · exact h1
      · omega
    · rw [sNext_value, ht]
      have h2e : 2*value (tailWord e)=value e := by rw [ht, he, Nat.pow_succ]; omega
      split
      · rw [← ht] ; have : value s+2*value (tailWord e)=value s+value e := by omega
        rw [this]; assumption
      · have : value s+value e+2*2^j=value s+2*value e := by rw [← ht, h2e]; omega
        rw [this]; exact h2


/-- All-input state growth of the square-root loop. -/
theorem sqStep_eq (a : Word) : sqStep a=pairWords (sNext a) (pairWords (tailWord (eP a)) (mP a)) := rfl

theorem proj3_length (a : Word) : (sP a).length+(eP a).length+(mP a).length≤a.length := by
  have h1 := projections_length a
  have h2 := projections_length (secondWord a)
  simp only [sP, eP, mP, Function.comp_apply]; omega

theorem sNext_length (a : Word) : (sNext a).length≤(sP a).length+(eP a).length+1 := by
  have h := condWord_length (lessOf mP (productOf cP cP)) sP cP a
  have hc : (cP a).length≤(sP a).length+(eP a).length+1 := by
    rw [cP, totalOf_spec]; exact total_length _ _
  unfold sNext; omega

theorem tailWord_length (w : Word) : (tailWord w).length≤w.length := by
  cases w <;> simp [tailWord]

theorem sqStep_growth (a : Word) (i : Nat) : ∃ s e, iter sqStep (i+1) a=pairWords s (pairWords e (mP a)) ∧
    s.length≤(sP a).length+(i+1)*(a.length+1) ∧ e.length≤(eP a).length := by
  have hp := proj3_length a
  induction i with
  | zero =>
    refine ⟨sNext a, tailWord (eP a), by rw [iter_succ, iter_zero, sqStep_eq], ?_, tailWord_length _⟩
    have := sNext_length a; omega
  | succ i ih =>
    obtain ⟨s, e, hi, hs, he⟩ := ih
    refine ⟨sNext (pairWords s (pairWords e (mP a))), tailWord e, ?_, ?_, ?_⟩
    · rw [iter_succ_outer, hi, sqStep_eq]
      simp [eP, mP, Function.comp_apply, firstWord_pair, secondWord_pair]
    · have h := sNext_length (pairWords s (pairWords e (mP a)))
      simp only [sP, eP, Function.comp_apply, firstWord_pair, secondWord_pair] at h
      have : (i+1+1)*(a.length+1)=(i+1)*(a.length+1)+(a.length+1) := Nat.succ_mul _ _
      omega
    · have := tailWord_length e; omega

def sqBound (L : Nat) : Nat := 3*(L*L)+9*L+2

theorem sqBound_polynomial : PolynomialBound sqBound := by
  have h := ((PolynomialBound.constant 3).mul (PolynomialBound.identity.mul PolynomialBound.identity)).add
    (((PolynomialBound.constant 9).mul PolynomialBound.identity).add (PolynomialBound.constant 2))
  exact PolynomialBound.weaken h (fun n => by unfold sqBound; omega)

theorem sqStep_iterate_polyTime : PolyTime (iterateWord sqStep) := by
  apply iterateWord_polyTime sqStep sqStep_polyTime sqBound sqBound_polynomial
  intro L a b hlen i hi
  cases i with
  | zero => simp only [iter_zero]; unfold sqBound; omega
  | succ i =>
    obtain ⟨s, e, h, hs, he⟩ := sqStep_growth a i
    rw [h, pairWords_length, pairWords_length]
    have hp := proj3_length a
    have hm : (i+1)*(a.length+1)≤L*(L+1) := Nat.mul_le_mul (by omega) (by omega)
    have : L*(L+1)=L*L+L := Nat.mul_succ L L
    unfold sqBound; omega

/-- Initial state `(0, 2^|trim m|, m)`. -/
def sqInit : Word → Word := pairWith (constWord []) (pairWith (pow2P trim) (fun w => w))
/-- `|trim m| + 1` rounds. -/
def sqCount : Word → Word := fun w => appendWord (pairWith trim (constWord [true]) w)

/-- The registered integer square root. -/
def isqrtW (w : Word) : Word := firstWord (iterateWith sqStep sqInit sqCount w)

theorem isqrtW_polyTime : PolyTime isqrtW := by
  have hinit : PolyTime sqInit := pairWith_polyTime _ _ (constWord_polyTime _)
    (pairWith_polyTime _ _ (pow2P_polyTime _ trim_polyTime) polyTime_id)
  have hcount : PolyTime sqCount := polyTime_comp (g:=appendWord) appendWord_polyTime
    (pairWith_polyTime _ _ trim_polyTime (constWord_polyTime _))
  exact polyTime_comp (g:=firstWord) firstWord_polyTime
    (iterateWith_polyTime _ _ _ sqStep_iterate_polyTime hinit hcount)

theorem sqrt_unique (s M : Nat) (h1 : s*s≤M) (h2 : M<(s+1)*(s+1)) : s=Nat.sqrt M := by
  have r1 := Nat.sqrt_le M
  have r2 := Nat.lt_succ_sqrt M
  apply Nat.le_antisymm
  · apply Classical.byContradiction; intro hn
    have : Nat.sqrt M+1≤s := by omega
    have := Nat.mul_le_mul this this
    change M<(Nat.sqrt M+1)*(Nat.sqrt M+1) at r2; omega
  · apply Classical.byContradiction; intro hn
    have : s+1≤Nat.sqrt M := by omega
    have := Nat.mul_le_mul this this
    omega

/-- **Spec of `isqrtW`**: Python `math.isqrt` of the value. -/
theorem isqrtW_value (w : Word) : value (isqrtW w)=Nat.sqrt (value w) := by
  have hn : value w<2^(trim w).length := by rw [← trim_value w]; exact value_lt_pow_length _
  have he : value (pow2P trim w)=2^(trim w).length := pow2P_value _ _
  have hlen : (sqCount w).length=(trim w).length+1 := by simp [sqCount, pairWith, constWord]
  obtain ⟨s', e', h, h1, h2⟩ := sqrt_loop (trim w).length [] (pow2P trim w) w he (by simp [value])
    (by
      rw [he]; simp only [value, Nat.zero_add]
      have h4 : 1≤2*2^(trim w).length := by have := Nat.two_pow_pos (trim w).length; omega
      have := Nat.le_mul_self (2*2^(trim w).length)
      omega)
  have hinit : sqInit w=pairWords [] (pairWords (pow2P trim w) w) := rfl
  show value (firstWord (iter sqStep (sqCount w).length (sqInit w)))=_
  rw [hlen, hinit, h, firstWord_pair]
  exact sqrt_unique _ _ h1 h2

/-! ### The baseline reliefs -/

/-- `K_i = alpha_i / gamma_i` in lowest terms. -/
def baselineAlpha : Nat → Nat
  | 0 => 2242245026203003802018052431725431392217746281178656483291286685735893759858287456517130407038728740648635688446997082934112391828363253527988876804762960120863684623433684002557491624687717319245096922504546882914915411815985238163720971541515529874412579499
  | 1 => 260145712526332685948466435816097192537140275684386467219843179433670481619696183309155933984307825690074736565001365449908652719190946472088917
  | _ => 689456532887748412341091025928864226525771923076135523368362606372605438775561506374295123777002660669424246711819671550662770641815708403075633707822895840615989537400762399810037110503526079054572620235058578456575
def baselineGamma : Nat → Nat
  | 0 => 57147125716600923783916002616533430154564570655381671800811764650186597423917830780487545449562372179830108045781473951178607984826944422562510896317930981603747205387834018420092549506934792622461160985014163949238779327561907323324030188281706406035111650943199314457301715827607119059435372352110592
  | 1 => 691585928146832159752067977281860194436864830637066342817273913109414059824039920319204771059788894454958801130496256694003658397398234389394632444658368896061479960736227580182528
  | _ => 3665779701564795034165604343510379340601513271792811770590326080473100698303516780632949102318357377360099846033853544092904865782250640151063054360488964161813805896072266351582953398581372788858797090127656750361835731599041893807103478762484147421184

theorem baselineK_eq (i : Nat) : baselineK i=(baselineAlpha i:Rat)/(baselineGamma i:Rat) := by
  rcases i with _ | _ | i
  · decide +kernel
  · decide +kernel
  · show baselineK 2=(baselineAlpha 2:Rat)/(baselineGamma 2:Rat); decide +kernel

theorem baselineGamma_pos (i : Nat) : 0<baselineGamma i := by
  rcases i with _ | _ | i
  · decide
  · decide
  · show 0<baselineGamma 2; decide

theorem q_repr (a g tau T k : Nat) (hg : 0<g) (hT : 0<T) :
    ((a:Rat)/(g:Rat))*((1/power k)*(tau:Rat)+(1/power k)/(64*(T:Rat)))=
      ((a*(64*T*tau+1) : Nat):Rat)/((g*(64*2^k)*T : Nat):Rat) := by
  push_cast
  unfold power
  have hgq : (0:Rat)<g := by exact_mod_cast hg
  have hTq : (0:Rat)<T := by exact_mod_cast hT
  have hg0 : (g:Rat)≠0 := Rat.ne_of_gt hgq
  have hT0 : (T:Rat)≠0 := Rat.ne_of_gt hTq
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]
  have i1 := Rat.mul_inv_cancel _ hT0
  have i2 : (64:Rat)*64⁻¹=1 := by decide +kernel
  grind

theorem floor_repr (q : Rat) (A B X : Nat) (hB : 0<B) (hq : q=(A:Rat)/(B:Rat)) :
    q.num.natAbs*X/q.den=A*X/B := by
  have hBq : (0:Rat)<(B:Rat) := by exact_mod_cast hB
  have h0 : 0≤q := by
    rw [hq]; have := Rat.mul_nonneg (show (0:Rat)≤A by exact_mod_cast Nat.zero_le A)
      (Rat.le_of_lt (Rat.inv_pos.mpr hBq))
    simpa only [Rat.div_def] using this
  have hf := SourceRounding.nonnegative_fraction q h0
  have hd : 0<q.den := Nat.pos_of_ne_zero q.den_nz
  have hdq : (0:Rat)<(q.den:Rat) := by exact_mod_cast hd
  have hcross : (q.num.natAbs:Rat)*(B:Rat)=(A:Rat)*(q.den:Rat) := by
    rw [hq] at hf
    simp only [Rat.div_def] at hf
    have i1 := Rat.mul_inv_cancel _ (show (q.den:Rat)≠0 by grind)
    have i2 := Rat.mul_inv_cancel _ (show (B:Rat)≠0 by grind)
    grind
  have hN : q.num.natAbs*B=A*q.den := by exact_mod_cast hcross
  rw [← Nat.mul_div_mul_right (q.num.natAbs*X) q.den hB]
  rw [show q.num.natAbs*X*B=(A*X)*q.den by
    rw [Nat.mul_assoc, Nat.mul_comm X B, ← Nat.mul_assoc, hN, Nat.mul_assoc, Nat.mul_comm q.den X,
      ← Nat.mul_assoc]]
  rw [Nat.mul_comm q.den B, Nat.mul_div_mul_right _ _ hd]

def rep2 (f : Word → Word) : Word → Word := fun w => appendWord (pairWith f f w)
theorem rep2_length (f : Word → Word) (w : Word) : (rep2 f w).length=2*(f w).length := by
  simp [rep2, pairWith]; omega
theorem rep2_polyTime (f : Word → Word) (hf : PolyTime f) : PolyTime (rep2 f) :=
  polyTime_comp (g:=appendWord) appendWord_polyTime (pairWith_polyTime _ _ hf hf)

/-- A word of length `2048 + 8 bitlen T`. -/
def precBits : Word → Word :=
  fun w => appendWord (pairWith (constWord (List.replicate 2048 false)) (rep2 (rep2 (rep2 trim))) w)
theorem precBits_length (w : Word) : (precBits w).length=baselinePrecision (value w) := by
  simp only [precBits, pairWith, appendWord_pair, List.length_append, constWord, List.length_replicate,
    rep2_length]
  rw [canonical_length _ (trim_canonical w), trim_value]
  unfold baselinePrecision; omega
theorem precBits_polyTime : PolyTime precBits :=
  polyTime_comp (g:=appendWord) appendWord_polyTime (pairWith_polyTime _ _ (constWord_polyTime _)
    (rep2_polyTime _ (rep2_polyTime _ (rep2_polyTime _ trim_polyTime))))

/-- `2^p`, `p = 2048 + 8 bitlen T`. -/
def precW : Word → Word := pow2P precBits
theorem precW_value (w : Word) : value (precW w)=2^(baselinePrecision (value w)) := by
  rw [precW, pow2P_value, precBits_length]
theorem precW_polyTime : PolyTime precW := pow2P_polyTime _ precBits_polyTime

/-- Numerator `alpha (64 T tau + 1) 4^p` of `q 4^p`. -/
def floorNumW (i : Nat) : Word → Word :=
  mulP (mulP (cst (baselineAlpha i)) (addP (mulP (mulP (cst 64) (fun w => w)) (cst (baselineLoad i)))
    (cst 1))) (mulP precW precW)
/-- Denominator `gamma 64 2^600 T` of `q`. -/
def floorDenW (i : Nat) : Word → Word := mulP (cst (baselineGamma i*(64*2^600))) (fun w => w)

/-- The registered baseline relief `floor_sqrt(factor_i*desired_i, 2048+8 bitlen T)`. -/
def baselineW (i : Nat) : Word → Word :=
  encW (fun w => isqrtW (divP (floorNumW i) (floorDenW i) w)) precW

theorem baselineW_polyTime (i : Nat) : PolyTime (baselineW i) := by
  have hnum : PolyTime (floorNumW i) := mulP_polyTime _ _ (mulP_polyTime _ _ (cst_polyTime _)
    (addP_polyTime _ _ (mulP_polyTime _ _ (mulP_polyTime _ _ (cst_polyTime _) polyTime_id)
      (cst_polyTime _)) (cst_polyTime _))) (mulP_polyTime _ _ precW_polyTime precW_polyTime)
  have hden : PolyTime (floorDenW i) := mulP_polyTime _ _ (cst_polyTime _) polyTime_id
  exact encW_polyTime _ _ (polyTime_comp (g:=isqrtW) isqrtW_polyTime (divP_polyTime _ _ hnum hden))
    precW_polyTime

theorem natPow_cast (k : Nat) : (((2^k : Nat)):Rat)=(2:Rat)^k := by push_cast; rfl

/-- **Spec of `baselineW`**: it represents the selected baseline relief, for every `T ≥ 1`. -/
theorem baselineW_represents (i : Nat) (t : Word) (ht : 1≤value t) :
    Represents (baselineW i t) (baselineRelief i (value t)) := by
  apply encW_represents
  · rw [precW_value]; exact Nat.two_pow_pos _
  · rw [isqrtW_value, divP_value, precW_value]
    simp only [floorNumW, floorDenW, mulP_value, addP_value, cst_value, precW_value]
    unfold baselineRelief
    rw [selection_q, baselineK_eq]
    unfold nu
    rw [q_repr _ _ _ _ 600 (baselineGamma_pos i) ht, SourceRounding.floorSqrt_literal,
      Nat.shiftLeft_eq, floor_repr _ _ _ _ (Nat.mul_pos (Nat.mul_pos (baselineGamma_pos i)
        (by have := Nat.two_pow_pos 600; omega)) ht) rfl, natPow_cast]
    rw [show 2*baselinePrecision (value t)=baselinePrecision (value t)+baselinePrecision (value t)
      by omega, Nat.pow_add]

end ConvexUnfolding.SectionI.ReliefSelection.Programs
