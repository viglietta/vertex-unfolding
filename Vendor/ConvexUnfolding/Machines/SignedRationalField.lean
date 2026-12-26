module

public import ConvexUnfolding.Machines.SignedRationalComparison
public import ConvexUnfolding.Machines.RegisteredSelection
public import ConvexUnfolding.Machines.Arithmetic.RegisteredBinaryTrim

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Registered signed rational field operations on the internal
format `pairWords [negative] (pairWords numerator denominator)`: negation,
addition, subtraction, multiplication, reciprocal and division. Each program
is a composition of the actual projection, pairing, binary multiplication,
addition, truncated subtraction, comparison, trimming, Boolean and selection
transducers, so every all-input `PolyTime` theorem is unconditional.

The value theorems require positive input denominators (and, for division,
state the reciprocal identity that holds for every numerator). Outputs are
not gcd-reduced here; `SignedRationalNormalization.normalizeWord` remains
the registered reduction. Magnitude fields are trimmed, which gives additive
length bounds suitable for bounded iteration.
-/

@[expose] public section
namespace ConvexUnfolding.SectionF.SignedRationalField

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionE.SignedRationalNormalization (encode signedValue)
open ConvexUnfolding.SectionF.RegisteredSelection

/-! ### Trimmed binary helpers -/

def product (a b : Word) : Word := trim (multiply a b)
def total (a b : Word) : Word := trim (add a b)
def gap (a b : Word) : Word := trim (add (subtract a b) (subtract b a))

theorem product_value (a b : Word) : value (product a b)=value a*value b := by
  rw [product,trim_value,multiply_value]

theorem total_value (a b : Word) : value (total a b)=value a+value b := by
  rw [total,trim_value,add_value]

theorem gap_value (a b : Word) : value (gap a b)=(value a-value b)+(value b-value a) := by
  rw [gap,trim_value,add_value,subtract_value,subtract_value]

theorem product_length (a b : Word) : (product a b).length≤a.length+b.length := by
  apply trim_length_of_value_lt
  rw [multiply_value,Nat.pow_add]
  exact Nat.mul_lt_mul'' (value_lt_pow_length a) (value_lt_pow_length b)

theorem total_length (a b : Word) : (total a b).length≤a.length+b.length+1 :=
  Nat.le_trans (trim_length _) (add_length a b)

theorem gap_length (a b : Word) : (gap a b).length≤a.length+b.length := by
  apply trim_length_of_value_lt
  rw [add_value,subtract_value,subtract_value,Nat.pow_add]
  have ha := value_lt_pow_length a
  have hb := value_lt_pow_length b
  have hpa : 0<2^a.length := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  have hpb : 0<2^b.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
  have h1 : 2^a.length≤2^a.length*2^b.length := Nat.le_mul_of_pos_right _ hpb
  have h2 : 2^b.length≤2^a.length*2^b.length := Nat.le_mul_of_pos_left _ hpa
  omega

def productOf (f g : Word → Word) (w : Word) : Word := trim (multiplyWord (pairWith f g w))
def totalOf (f g : Word → Word) (w : Word) : Word := trim (addWord (pairWith f g w))
def differenceOf (f g : Word → Word) (w : Word) : Word := subtractWord (pairWith f g w)
def lessOf (f g : Word → Word) (w : Word) : Word := compareWord (pairWith f g w)

theorem productOf_spec (f g : Word → Word) (w : Word) : productOf f g w=product (f w) (g w) := by
  simp [productOf,product,pairWith]
theorem totalOf_spec (f g : Word → Word) (w : Word) : totalOf f g w=total (f w) (g w) := by
  simp [totalOf,total,pairWith]
theorem differenceOf_spec (f g : Word → Word) (w : Word) :
    differenceOf f g w=subtract (f w) (g w) := by
  simp [differenceOf,pairWith,subtractWord]
theorem lessOf_spec (f g : Word → Word) (w : Word) :
    lessOf f g w=[decide (value (f w)<value (g w))] := by
  simp [lessOf,pairWith,compareWord,less_eq_decide]

theorem productOf_polyTime (f g : Word → Word) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (productOf f g) :=
  polyTime_comp (g:=trim) trim_polyTime
    (polyTime_comp (g:=multiplyWord) multiplyWord_polyTime (pairWith_polyTime f g hf hg))
theorem totalOf_polyTime (f g : Word → Word) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (totalOf f g) :=
  polyTime_comp (g:=trim) trim_polyTime
    (polyTime_comp (g:=addWord) addWord_polyTime (pairWith_polyTime f g hf hg))
theorem differenceOf_polyTime (f g : Word → Word) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (differenceOf f g) :=
  polyTime_comp (g:=subtractWord) subtractWord_polyTime (pairWith_polyTime f g hf hg)
theorem lessOf_polyTime (f g : Word → Word) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (lessOf f g) :=
  polyTime_comp (g:=compareWord) compareWord_polyTime (pairWith_polyTime f g hf hg)

/-! ### Field accessors of one or two encoded rationals -/

def sign (x : Word) := firstWord x
def numerator (x : Word) := firstWord (secondWord x)
def denominator (x : Word) := secondWord (secondWord x)

theorem sign_polyTime : PolyTime sign := firstWord_polyTime
theorem numerator_polyTime : PolyTime numerator := firstWord_polyTime.comp secondWord_polyTime
theorem denominator_polyTime : PolyTime denominator := secondWord_polyTime.comp secondWord_polyTime

@[simp] theorem sign_encode (s : Bool) (n d : Word) : sign (encode s n d)=[s] := by
  simp [sign,encode]
@[simp] theorem numerator_encode (s : Bool) (n d : Word) : numerator (encode s n d)=n := by
  simp [numerator,encode]
@[simp] theorem denominator_encode (s : Bool) (n d : Word) : denominator (encode s n d)=d := by
  simp [denominator,encode]

def leftOf (f : Word → Word) (w : Word) := f (firstWord w)
def rightOf (f : Word → Word) (w : Word) := f (secondWord w)
theorem leftOf_polyTime (f : Word → Word) (hf : PolyTime f) : PolyTime (leftOf f) :=
  polyTime_comp (g:=f) hf firstWord_polyTime
theorem rightOf_polyTime (f : Word → Word) (hf : PolyTime f) : PolyTime (rightOf f) :=
  polyTime_comp (g:=f) hf secondWord_polyTime

/-- Signed integer numerator of the internal format. -/
def signedInt (s : Bool) (k : Nat) : Int := if s then -(k:Int) else (k:Int)

theorem signedValue_eq (s : Bool) (n d : Word) :
    signedValue s n d=mkRat (signedInt s (value n)) (value d) := by
  cases s <;> simp [signedValue,signedInt,Rat.neg_mkRat]

theorem signedInt_mul_nat (s : Bool) (k j : Nat) :
    signedInt s k*(j:Int)=signedInt s (k*j) := by
  cases s <;> simp [signedInt,Int.neg_mul,Int.natCast_mul]

theorem signedInt_mul (s t : Bool) (a b : Nat) :
    signedInt s a*signedInt t b=signedInt (s.xor t) (a*b) := by
  cases s <;> cases t <;> simp [signedInt,Int.neg_mul,Int.mul_neg,Int.natCast_mul]

/-! ### Negation -/

def ratNeg : Word → Word := pairWith (combine (fun a _ => !a) sign sign) secondWord

theorem ratNeg_polyTime : PolyTime ratNeg :=
  pairWith_polyTime _ _ (combine_polyTime _ _ _ sign_polyTime sign_polyTime) secondWord_polyTime

theorem ratNeg_encode (s : Bool) (n d : Word) : ratNeg (encode s n d)=encode (!s) n d := by
  simp [ratNeg,pairWith,combine_spec,sign,encode]

theorem ratNeg_value (s : Bool) (n d : Word) :
    signedValue (!s) n d= -signedValue s n d := by
  cases s <;> simp [signedValue,Rat.neg_neg]

/-! ### Multiplication -/

def ratMul : Word → Word :=
  pairWith (combine Bool.xor (leftOf sign) (rightOf sign))
    (pairWith (productOf (leftOf numerator) (rightOf numerator))
      (productOf (leftOf denominator) (rightOf denominator)))

theorem ratMul_polyTime : PolyTime ratMul :=
  pairWith_polyTime _ _
    (combine_polyTime _ _ _ (leftOf_polyTime _ sign_polyTime) (rightOf_polyTime _ sign_polyTime))
    (pairWith_polyTime _ _
      (productOf_polyTime _ _ (leftOf_polyTime _ numerator_polyTime)
        (rightOf_polyTime _ numerator_polyTime))
      (productOf_polyTime _ _ (leftOf_polyTime _ denominator_polyTime)
        (rightOf_polyTime _ denominator_polyTime)))

theorem ratMul_encode (s t : Bool) (n d m e : Word) :
    ratMul (pairWords (encode s n d) (encode t m e))=
      encode (s.xor t) (product n m) (product d e) := by
  simp [ratMul,pairWith,combine_spec,productOf_spec,leftOf,rightOf,encode,sign,numerator,denominator]

theorem ratMul_value (s t : Bool) (n d m e : Word) :
    signedValue (s.xor t) (product n m) (product d e)=
      signedValue s n d*signedValue t m e := by
  rw [signedValue_eq,signedValue_eq,signedValue_eq,product_value,product_value,
    Rat.mkRat_mul_mkRat,signedInt_mul]

theorem ratMul_denominator_pos (d e : Word) (hd : 0<value d) (he : 0<value e) :
    0<value (product d e) := by
  rw [product_value]
  exact Nat.mul_pos hd he

/-! ### Addition -/

def crossLeft := productOf (leftOf numerator) (rightOf denominator)
def crossRight := productOf (rightOf numerator) (leftOf denominator)
def sameSign := combine (fun a b => a==b) (leftOf sign) (rightOf sign)
def sumMagnitude := condWord sameSign (totalOf crossLeft crossRight)
  (totalOf (differenceOf crossLeft crossRight) (differenceOf crossRight crossLeft))
def sumSign :=
  combine (· || ·) (combine (· && ·) (leftOf sign) (rightOf sign))
    (combine (· || ·)
      (combine (· && ·) (combine (fun a b => a && !b) (leftOf sign) (rightOf sign))
        (lessOf crossRight crossLeft))
      (combine (· && ·) (combine (fun a b => !a && b) (leftOf sign) (rightOf sign))
        (lessOf crossLeft crossRight)))
def ratAdd : Word → Word :=
  pairWith sumSign (pairWith sumMagnitude (productOf (leftOf denominator) (rightOf denominator)))

theorem crossLeft_polyTime : PolyTime crossLeft :=
  productOf_polyTime _ _ (leftOf_polyTime _ numerator_polyTime) (rightOf_polyTime _ denominator_polyTime)
theorem crossRight_polyTime : PolyTime crossRight :=
  productOf_polyTime _ _ (rightOf_polyTime _ numerator_polyTime) (leftOf_polyTime _ denominator_polyTime)
theorem sameSign_polyTime : PolyTime sameSign :=
  combine_polyTime _ _ _ (leftOf_polyTime _ sign_polyTime) (rightOf_polyTime _ sign_polyTime)
theorem sumMagnitude_polyTime : PolyTime sumMagnitude :=
  condWord_polyTime _ _ _ sameSign_polyTime
    (totalOf_polyTime _ _ crossLeft_polyTime crossRight_polyTime)
    (totalOf_polyTime _ _ (differenceOf_polyTime _ _ crossLeft_polyTime crossRight_polyTime)
      (differenceOf_polyTime _ _ crossRight_polyTime crossLeft_polyTime))
theorem sumSign_polyTime : PolyTime sumSign :=
  combine_polyTime _ _ _
    (combine_polyTime _ _ _ (leftOf_polyTime _ sign_polyTime) (rightOf_polyTime _ sign_polyTime))
    (combine_polyTime _ _ _
      (combine_polyTime _ _ _
        (combine_polyTime _ _ _ (leftOf_polyTime _ sign_polyTime) (rightOf_polyTime _ sign_polyTime))
        (lessOf_polyTime _ _ crossRight_polyTime crossLeft_polyTime))
      (combine_polyTime _ _ _
        (combine_polyTime _ _ _ (leftOf_polyTime _ sign_polyTime) (rightOf_polyTime _ sign_polyTime))
        (lessOf_polyTime _ _ crossLeft_polyTime crossRight_polyTime)))
theorem ratAdd_polyTime : PolyTime ratAdd :=
  pairWith_polyTime _ _ sumSign_polyTime
    (pairWith_polyTime _ _ sumMagnitude_polyTime
      (productOf_polyTime _ _ (leftOf_polyTime _ denominator_polyTime)
        (rightOf_polyTime _ denominator_polyTime)))

/-- The Boolean sign and binary magnitude actually emitted by `ratAdd`. -/
def addSign (s t : Bool) (a b : Word) : Bool :=
  (s && t) || (((s && !t) && decide (value b<value a)) || ((!s && t) && decide (value a<value b)))
def addMagnitude (s t : Bool) (a b : Word) : Word :=
  if s==t then total a b else total (subtract a b) (subtract b a)

theorem ratAdd_encode (s t : Bool) (n d m e : Word) :
    ratAdd (pairWords (encode s n d) (encode t m e))=
      encode (addSign s t (product n e) (product m d))
        (addMagnitude s t (product n e) (product m d)) (product d e) := by
  simp [ratAdd,pairWith,sumSign,sumMagnitude,sameSign,crossLeft,crossRight,condWord_spec,
    combine_spec,productOf_spec,totalOf_spec,differenceOf_spec,lessOf_spec,leftOf,rightOf,
    encode,sign,numerator,denominator,addSign,addMagnitude]

theorem addMagnitude_value (s t : Bool) (a b : Word) :
    value (addMagnitude s t a b)=
      if s==t then value a+value b else (value a-value b)+(value b-value a) := by
  unfold addMagnitude
  split <;> simp [total_value,subtract_value]

theorem add_signedInt (s t : Bool) (a b : Word) :
    signedInt (addSign s t a b) (value (addMagnitude s t a b))=
      signedInt s (value a)+signedInt t (value b) := by
  rw [addMagnitude_value]
  unfold addSign
  generalize value a=x
  generalize value b=y
  cases s <;> cases t <;> simp [signedInt] <;> (try split) <;> omega

/-- Exact rational addition for positive denominators, with no reduced-input
premise. The output denominator is the positive trimmed product. -/
theorem ratAdd_value (s t : Bool) (n d m e : Word) (hd : 0<value d) (he : 0<value e) :
    signedValue (addSign s t (product n e) (product m d))
        (addMagnitude s t (product n e) (product m d)) (product d e)=
      signedValue s n d+signedValue t m e := by
  rw [signedValue_eq,signedValue_eq,signedValue_eq,add_signedInt,product_value,product_value,
    product_value,Rat.mkRat_add_mkRat _ _ (Nat.ne_of_gt hd) (Nat.ne_of_gt he),
    signedInt_mul_nat,signedInt_mul_nat]

/-! ### Subtraction, reciprocal and division -/

def ratSub : Word → Word := fun w => ratAdd (pairWith firstWord (rightOf ratNeg) w)

theorem ratSub_polyTime : PolyTime ratSub :=
  polyTime_comp (g:=ratAdd) ratAdd_polyTime
    (pairWith_polyTime _ _ firstWord_polyTime (rightOf_polyTime _ ratNeg_polyTime))

theorem ratSub_encode (s t : Bool) (n d m e : Word) :
    ratSub (pairWords (encode s n d) (encode t m e))=
      encode (addSign s (!t) (product n e) (product m d))
        (addMagnitude s (!t) (product n e) (product m d)) (product d e) := by
  simp only [ratSub,pairWith,rightOf,firstWord_pair,secondWord_pair,ratNeg_encode,ratAdd_encode]

theorem ratSub_value (s t : Bool) (n d m e : Word) (hd : 0<value d) (he : 0<value e) :
    signedValue (addSign s (!t) (product n e) (product m d))
        (addMagnitude s (!t) (product n e) (product m d)) (product d e)=
      signedValue s n d-signedValue t m e := by
  rw [ratAdd_value s (!t) n d m e hd he,ratNeg_value,Rat.sub_eq_add_neg]

def ratInv : Word → Word := pairWith sign (pairWith denominator numerator)

theorem ratInv_polyTime : PolyTime ratInv :=
  pairWith_polyTime _ _ sign_polyTime
    (pairWith_polyTime _ _ denominator_polyTime numerator_polyTime)

theorem ratInv_encode (s : Bool) (n d : Word) : ratInv (encode s n d)=encode s d n := by
  simp [ratInv,pairWith,encode,sign,numerator,denominator]

/-- Swapping the magnitude fields is the reciprocal for every numerator and
denominator, with the usual convention that the reciprocal of zero is zero. -/
theorem ratInv_value (s : Bool) (n d : Word) :
    signedValue s d n=(signedValue s n d)⁻¹ := by
  rw [signedValue_eq,signedValue_eq,←Rat.divInt_ofNat,←Rat.divInt_ofNat,Rat.inv_divInt]
  cases s
  · simp [signedInt]
  · simp only [signedInt,ite_true]
    rw [Rat.divInt_neg']

def ratDiv : Word → Word := fun w => ratMul (pairWith firstWord (rightOf ratInv) w)

theorem ratDiv_polyTime : PolyTime ratDiv :=
  polyTime_comp (g:=ratMul) ratMul_polyTime
    (pairWith_polyTime _ _ firstWord_polyTime (rightOf_polyTime _ ratInv_polyTime))

theorem ratDiv_encode (s t : Bool) (n d m e : Word) :
    ratDiv (pairWords (encode s n d) (encode t m e))=
      encode (s.xor t) (product n e) (product d m) := by
  simp only [ratDiv,pairWith,rightOf,firstWord_pair,secondWord_pair,ratInv_encode,ratMul_encode]

theorem ratDiv_value (s t : Bool) (n d m e : Word) :
    signedValue (s.xor t) (product n e) (product d m)=
      signedValue s n d/signedValue t m e := by
  rw [ratMul_value,ratInv_value t m e,Rat.div_def]

/-- The quotient has a positive denominator exactly when the dividend's
denominator and the divisor's numerator are positive. -/
theorem ratDiv_denominator_pos (d m : Word) (hd : 0<value d) (hm : 0<value m) :
    0<value (product d m) := ratMul_denominator_pos d m hd hm

/-! ### Additive field-length bounds on encoded inputs -/

theorem addMagnitude_length (s t : Bool) (a b : Word) :
    (addMagnitude s t a b).length≤a.length+b.length+1 := by
  unfold addMagnitude
  split
  · exact total_length a b
  · apply trim_length_of_value_lt
    rw [add_value,subtract_value,subtract_value]
    have ha := value_lt_pow_length a
    have hb := value_lt_pow_length b
    have h1 : 2^a.length≤2^(a.length+b.length+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2^b.length≤2^(a.length+b.length+1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

theorem ratAdd_field_lengths (s t : Bool) (n d m e : Word) :
    (addMagnitude s t (product n e) (product m d)).length≤n.length+e.length+m.length+d.length+1 ∧
    (product d e).length≤d.length+e.length := by
  have h := addMagnitude_length s t (product n e) (product m d)
  have h1 := product_length n e
  have h2 := product_length m d
  exact ⟨by omega,product_length d e⟩

end ConvexUnfolding.SectionF.SignedRationalField
