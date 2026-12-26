import Bridge.EmitRat

namespace Bridge.Emit.Q
open Complexity ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionE.RegisteredPairMaps
open SectionE.SignedRationalNormalization (encode)
open SectionF.RegisteredListFold (encodeList)
open SectionF.SignedRationalField (product product_value)
open SectionI.Reg (ratWord natBits_value mapWith_spec)
open SectionI.Reg3 (prodL prodW prodW_polyTime prodW_value prodL_pos dvd_prodL
  sumW sumW_polyTime sumW_value)

def den (w : Word) := secondWord (secondWord w)
def num (w : Word) := firstWord (secondWord w)
def denominators := across (fun w => den (secondWord w)) (fun _ => []) (fun w => w)
def common (w : Word) := prodW (denominators w)

theorem den_poly : PolyTime den :=
  polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime
theorem num_poly : PolyTime num :=
  polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime
theorem common_poly : PolyTime common :=
  polyTime_comp (g:=prodW) prodW_polyTime
    (across_poly (polyTime_comp (g:=den) den_poly secondWord_polyTime)
      (const_poly []) polyTime_id)

def part (negative : Bool) (z : Word) : Word :=
  let x := secondWord z
  let answer := product (num x) (quotient (firstWord z) (den x))
  if (firstWord x).headD false then
    (if negative then answer else []) else (if negative then [] else answer)

theorem part_poly (b : Bool) : PolyTime (part b) := by
  have op := Emit.mul_poly (polyTime_comp (g:=num) num_poly secondWord_polyTime)
    (Emit.div_poly firstWord_polyTime (polyTime_comp (g:=den) den_poly secondWord_polyTime))
  have sign := polyTime_comp firstWord_polyTime secondWord_polyTime
  cases b
  · exact cond_poly sign (const_poly []) op
  · exact cond_poly sign op (const_poly [])

def subtotal (b : Bool) (w : Word) :=
  sumW (across (part b) common (fun x => x) w)
def sum (w : Word) :=
  div (sub (cast (subtotal false w)) (cast (subtotal true w))) (cast (common w))

theorem subtotal_poly (b : Bool) : PolyTime (subtotal b) :=
  polyTime_comp (g:=sumW) sumW_polyTime (across_poly (part_poly b) common_poly polyTime_id)

theorem sum_poly : PolyTime sum :=
  div_poly (sub_poly (polyTime_comp (g:=cast) cast_poly (subtotal_poly false))
    (polyTime_comp (g:=cast) cast_poly (subtotal_poly true)))
    (polyTime_comp (g:=cast) cast_poly common_poly)

def rationals (xs : List Rat) := encodeList (xs.map ratWord)

theorem common_spec (xs : List Rat) : value (common (rationals xs)) = prodL (xs.map Rat.den) := by
  simp only [common,denominators,across,rationals,mapWith_spec,prodW_value,List.map_map,
    Function.comp_def,secondWord_pair,den,ratWord,encode,natBits_value]

def contribution (b : Bool) (D : Nat) (q : Rat) : Nat :=
  if decide (q.num < 0) = b then q.num.natAbs * (D / q.den) else 0

theorem part_spec (b : Bool) (w : Word) (q : Rat) :
    value (part b (pairWords w (ratWord q))) = contribution b (value w) q := by
  simp only [part,ratWord,encode,den,num,firstWord_pair,secondWord_pair,List.headD_cons]
  cases b <;> by_cases e : q.num < 0 <;>
    simp [contribution,e,product_value,quotient_value,natBits_value,value]

theorem subtotal_spec (b : Bool) (xs : List Rat) :
    value (subtotal b (rationals xs)) = (xs.map (contribution b (prodL (xs.map Rat.den)))).sum := by
  have eq := common_spec xs
  rw [rationals] at eq
  simp only [subtotal,rationals,across,mapWith_spec,sumW_value,List.map_map,Function.comp_def,
    part_spec,eq]

theorem scaled (q : Rat) (D : Nat) (dvd : q.den ∣ D) :
    (contribution false D q : Rat) - (contribution true D q : Rat) = q * (D:Rat) := by
  have cancel : q * (q.den:Rat) = (q.num:Rat) := by
    have e := Rat.mkRat_self q
    rw [Rat.mkRat_eq_div] at e
    exact (congrArg (fun a : Rat => a * (q.den:Rat)) e.symm).trans
      (Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr q.den_pos)))
  have factor : (D:Rat) = (q.den:Rat) * ((D/q.den : Nat):Rat) := by
    rw [←Rat.natCast_mul,Nat.mul_div_cancel' dvd]
  rw [factor,←Rat.mul_assoc,cancel]
  by_cases e : q.num < 0
  · have neg : (q.num.natAbs : Int) = -q.num := by omega
    simp only [contribution,e,decide_true,Bool.true_eq_false,ite_false,ite_true,Rat.natCast_mul,
      Rat.natCast_ofNat,←Rat.intCast_natCast q.num.natAbs,neg,Rat.intCast_neg]
    grind
  · have pos : (q.num.natAbs : Int) = q.num := by omega
    simp only [contribution,e,decide_false,Bool.false_eq_true,ite_false,ite_true,Rat.natCast_mul,
      Rat.natCast_ofNat,←Rat.intCast_natCast q.num.natAbs,pos]
    grind

theorem scaled_sum (xs : List Rat) (D : Nat) (dvd : ∀ q ∈ xs, q.den ∣ D) :
    (((xs.map (contribution false D)).sum : Nat) : Rat) -
      (((xs.map (contribution true D)).sum : Nat) : Rat) = xs.sum * (D:Rat) := by
  induction xs with
  | nil => simp; grind
  | cons q qs ih =>
    have e := scaled q D (dvd q (by simp))
    have tail := ih (fun x hx => dvd _ (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons,Rat.natCast_add]
    grind

theorem sum_spec (xs : List Rat) : sum (rationals xs) = ratWord xs.sum := by
  let D := prodL (xs.map Rat.den)
  have hp : 0 < D := prodL_pos _ (by
    intro k h
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
    exact q.den_pos)
  have all (q : Rat) (hq : q ∈ xs) : q.den ∣ D :=
    dvd_prodL _ _ (List.mem_map_of_mem hq)
  rw [sum,cast_spec,cast_spec,cast_spec,subtotal_spec,subtotal_spec,common_spec,
    sub_spec,div_spec,scaled_sum xs D all]
  change ratWord (xs.sum * (D:Rat) / (D:Rat)) = _
  rw [Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hp))]

end Bridge.Emit.Q
