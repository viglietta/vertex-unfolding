import Bridge.EmitPadding
import Bridge.ChainInput
import ConvexUnfolding.Machines.Arithmetic.RegisteredBinaryQuotient

namespace Bridge.Emit
open Complexity SingleCut ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open SectionF.SignedRationalField (product total product_value total_value productOf_polyTime
  productOf_spec totalOf_polyTime totalOf_spec differenceOf_polyTime differenceOf_spec)

variable {f g : Word → Word} {n : Nat}

theorem mul_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun z => product (f z) (g z)) :=
  polyTime_congr (productOf_spec f g) (productOf_polyTime _ _ hf hg)

theorem add_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun z => SectionF.SignedRationalField.total (f z) (g z)) :=
  polyTime_congr (totalOf_spec f g) (totalOf_polyTime _ _ hf hg)

theorem sub_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun z => subtract (f z) (g z)) :=
  polyTime_congr (differenceOf_spec f g) (differenceOf_polyTime _ _ hf hg)

theorem div_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun z => quotient (f z) (g z)) :=
  polyTime_congr (fun _ => quotientWord_pair _ _)
    (polyTime_comp (g:=quotientWord) quotientWord_polyTime (pair_poly hf hg))

def units (half bonus : Bool) (x : Word) : Word := if half then bonus :: x else x

theorem units_poly (half bonus : Bool) (hf : PolyTime f) :
    PolyTime (fun w => units half bonus (f w)) := by
  cases half
  · exact hf
  · exact cat_poly (const_poly [bonus]) hf

theorem unit_value (half bonus : Bool) (x : Word) :
    value (units half bonus x) = if half then 2 * value x + bonus.toNat else value x := by
  cases half <;> cases bonus <;> simp [units,value,bit,Nat.add_comm]

def context (z : Word) := pairWords (scale z) (width z)
def base (c : Word) := product (firstWord c) (secondWord c)
def pad (half : Bool) (c : Word) := units half false (false :: base c)

theorem context_poly : PolyTime context := pair_poly scale_poly width_poly
theorem base_poly : PolyTime base := mul_poly firstWord_polyTime secondWord_polyTime
theorem pad_poly (t : Bool) : PolyTime (pad t) :=
  units_poly _ _ (cat_poly (const_poly [false]) base_poly)

def litBlock (t : Bool) (c x : Word) : List Word :=
  [pad t c,units t true (base c),
    units t true (product (firstWord c) (subtract (secondWord c) x))] ++
    if t then [] else [[true]]

def ordinaryBlock (t : Bool) (c x : Word) : List Word :=
  [pad t c,units t false (product (firstWord c) (slotWeight x))]

def applyBlock (h : Word → Word → List Word) (z : Word) :=
  encodeList (h (firstWord z) (secondWord z))

theorem litBlock_poly (t : Bool) : PolyTime (applyBlock (litBlock t)) := by
  have a := polyTime_comp (g:=pad t) (pad_poly t) firstWord_polyTime
  have b := units_poly t true (polyTime_comp (g:=base) base_poly firstWord_polyTime)
  have q := units_poly t true (mul_poly (polyTime_comp firstWord_polyTime firstWord_polyTime)
    (sub_poly (polyTime_comp secondWord_polyTime firstWord_polyTime) secondWord_polyTime))
  exact pair_poly a (pair_poly b (pair_poly q (const_poly (encodeList (if t then [] else [[true]])))))

theorem ordinaryBlock_poly (t : Bool) : PolyTime (applyBlock (ordinaryBlock t)) :=
  pair_poly (polyTime_comp (g:=pad t) (pad_poly t) firstWord_polyTime)
    (pair_poly (units_poly t false (mul_poly (polyTime_comp firstWord_polyTime firstWord_polyTime)
      (polyTime_comp (g:=slotWeight) slotWeight_poly secondWord_polyTime))) (const_poly []))

variable (I : Instance n)

theorem base_spec : value (base (context (NCLWord.encode I))) = Padded.B I.problem := by
  rw [base,context,firstWord_pair,secondWord_pair,product_value,scale_spec,width_spec]
  rfl

theorem pad_spec (t : Bool) :
    value (pad t (context (NCLWord.encode I))) =
      if t then 2 * (2 * Padded.B I.problem) else 2 * Padded.B I.problem := by
  rw [pad,unit_value,value,base_spec]
  simp [bit]

noncomputable def values {ι : Type} (d : Problem ι) (t : Bool) (xs : List (Padded.Point d)) :=
  if t then (xs.filter (Chain.onColumn d)).map (Chain.halfUnits d)
  else xs.map (Padded.w d)

theorem values_append {ι : Type} (d : Problem ι) (t : Bool) (xs ys : List (Padded.Point d)) :
    values d t (xs ++ ys) = values d t xs ++ values d t ys := by
  cases t <;> simp [values]

theorem pad_value (t : Bool) (i : Fin (Padded.s I.problem)) :
    [value (pad t (context (NCLWord.encode I)))] = values I.problem t [.spacer i] := by
  rw [pad_spec]
  cases t <;> rfl

theorem literal_value (t : Bool) (i : Fin (Padded.s I.problem)) (l : Marked.Lit (Var n)) :
    (litBlock t (context (NCLWord.encode I))
      (weightWord (pairWords (allRows (NCLWord.encode I)) (lit l)))).map value =
        values I.problem t [.spacer i,.P l,.Q l,.Y l] := by
  simp only [litBlock,List.map_append,List.map_cons,List.map_nil,pad_spec,unit_value,
    base_spec,product_value,subtract_value,weight_spec]
  rw [context,firstWord_pair,secondWord_pair,scale_spec,width_spec]
  cases t <;> rfl

theorem ordinary_value (t : Bool) (i : Fin (Padded.s I.problem))
    (j : Slots.Item I.problem.cnf) :
    (ordinaryBlock t (context (NCLWord.encode I)) (slot j.val)).map value =
      values I.problem t [.spacer i,.ordinary j] := by
  simp only [ordinaryBlock,List.map_cons,List.map_nil,pad_spec,unit_value,product_value,slotWeight_spec]
  rw [context,firstWord_pair,scale_spec]
  cases t <;> rfl

end Bridge.Emit
