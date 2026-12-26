import Bridge.EmitLoad
import ConvexUnfolding.Nets.Registered.AnnW
import ConvexUnfolding.Nets.Registered.Heights

namespace Bridge.Emit.Q
open Complexity ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionE.RegisteredPairMaps SectionC.DyadicBounds
open SectionF.SignedRationalField (product product_value ratSub ratSub_polyTime)
open SectionI.Reg (ratWord ratWord_represents)
open SectionI.Reg2 (qAdd qMul qInv qNeg qAdd_spec qMul_spec qInv_spec qNeg_spec
  qAdd_polyTime qMul_polyTime qInv_polyTime qNeg_polyTime)
open SectionI.Reg3 (powTwoW powTwoW_polyTime powTwoW_eq value_pw floorSqrt_word)
open SectionI.Reg4 (normW normW_ratWord normW_polyTime)
open SectionI.ReliefSelection.Programs (encW encW_polyTime encW_represents isqrtW
  isqrtW_value isqrtW_polyTime)
variable {f g : Word → Word}

def add (x y : Word) := qAdd (pairWords x y)
def sub (x y : Word) := normW (ratSub (pairWords x y))
def mul (x y : Word) := qMul (pairWords x y)
def div (x y : Word) := mul x (qInv y)

theorem add_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun z => add (f z) (g z)) :=
  polyTime_comp (g:=qAdd) qAdd_polyTime (pair_poly hf hg)
theorem sub_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun z => sub (f z) (g z)) :=
  polyTime_comp (g:=normW) normW_polyTime
    (polyTime_comp (g:=ratSub) ratSub_polyTime (pair_poly hf hg))
theorem mul_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun z => mul (f z) (g z)) :=
  polyTime_comp (g:=qMul) qMul_polyTime (pair_poly hf hg)
theorem div_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun z => div (f z) (g z)) :=
  mul_poly hf (polyTime_comp (g:=qInv) qInv_polyTime hg)

@[simp] theorem add_spec (a b : Rat) :
    add (ratWord a) (ratWord b) = ratWord (a+b) := qAdd_spec a b
@[simp] theorem sub_spec (a b : Rat) :
    sub (ratWord a) (ratWord b) = ratWord (a-b) :=
  normW_ratWord ((ratWord_represents a).sub (ratWord_represents b))
@[simp] theorem mul_spec (a b : Rat) :
    mul (ratWord a) (ratWord b) = ratWord (a*b) := qMul_spec a b
@[simp] theorem div_spec (a b : Rat) :
    div (ratWord a) (ratWord b) = ratWord (a/b) := by
  rw [div,qInv_spec,mul_spec,Rat.div_def,Rat.div_def,Rat.one_mul]

def cast (w : Word) := normW (encW (fun x => x) (fun _ => [true]) w)
def dyadic (w : Word) := qInv (cast (powTwoW w))

theorem cast_poly : PolyTime cast :=
  polyTime_comp (g:=normW) normW_polyTime (encW_polyTime _ _ polyTime_id (const_poly [true]))
theorem dyadic_poly : PolyTime dyadic :=
  polyTime_comp (g:=qInv) qInv_polyTime (polyTime_comp (g:=cast) cast_poly powTwoW_polyTime)

theorem cast_spec (w : Word) : cast w = ratWord (value w : Rat) := by
  apply normW_ratWord
  apply encW_represents
  · decide
  · change (value w : Rat) / ((1:Nat) : Rat) = _
    rw [Rat.natCast_ofNat,Rat.div_def,show (1:Rat)⁻¹ = 1 by decide +kernel,Rat.mul_one]

theorem dyadic_spec (w : Word) : dyadic w = ratWord (radius w.length) := by
  rw [dyadic,cast_spec,powTwoW_eq,value_pw,qInv_spec,radius,power]
  simp

def integerRoot (x p : Word) :=
  isqrtW (quotient (product (firstWord (secondWord x)) (powTwoW (p ++ p)))
    (secondWord (secondWord x)))

def round (x p : Word) := div (cast (integerRoot x p)) (cast (powTwoW p))

theorem integerRoot_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun z => integerRoot (f z) (g z)) := by
  have s := polyTime_comp secondWord_polyTime hf
  exact polyTime_comp (g:=isqrtW) isqrtW_polyTime (Emit.div_poly
    (Emit.mul_poly (polyTime_comp firstWord_polyTime s)
      (polyTime_comp (g:=powTwoW) powTwoW_polyTime (cat_poly hg hg)))
    (polyTime_comp secondWord_polyTime s))

theorem round_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun z => round (f z) (g z)) :=
  div_poly (polyTime_comp (g:=cast) cast_poly (integerRoot_poly hf hg))
    (polyTime_comp (g:=cast) cast_poly (polyTime_comp (g:=powTwoW) powTwoW_polyTime hg))

theorem round_spec (a : Rat) (p : Word) :
    round (ratWord a) p = ratWord (SectionC.SourceRounding.floorSqrt a p.length) := by
  rw [round,cast_spec,cast_spec,div_spec,integerRoot,isqrtW_value,quotient_value,
    product_value,powTwoW_eq,powTwoW_eq,value_pw,value_pw,List.length_append,←Nat.two_mul,
    floorSqrt_word (ratWord_represents a)]
  simp

end Bridge.Emit.Q
