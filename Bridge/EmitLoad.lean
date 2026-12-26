import Bridge.EmitMiddle

namespace Bridge.Emit
open Complexity SingleCut ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionF.RegisteredListFold (encodeList)
open SectionF.SignedRationalField (product product_value total_value)
open SectionI.Reg3 (powTwoW powTwoW_eq value_pw encodeList_append)
variable {n : Nat}

abbrev plus := SectionF.SignedRationalField.total

def halfWidth (z : Word) := quotient (base (context z)) [false,true]
def offset (z : Word) := subtract (product (scale z) (load z)) (halfWidth z)
def span64 (z : Word) := product (powTwoW (ones 6)) (halfWidth z)
def modulus (z : Word) := plus (span64 z) [true]
def numerator (z : Word) := plus (plus (plus (mass z) (offset z)) [true]) (span64 z)
def center (z : Word) := product (product (powTwoW (ones 510)) (modulus z))
  (quotient (numerator z) (modulus z))
def firstEnd (z : Word) := subtract (center z) (offset z)
def lastEnd (z : Word) := subtract (plus (product [false,true] (center z)) (offset z)) (mass z)

theorem halfWidth_poly : PolyTime halfWidth :=
  div_poly (polyTime_comp (g:=base) base_poly context_poly) (const_poly [false,true])
theorem offset_poly : PolyTime offset := sub_poly (mul_poly scale_poly load_poly) halfWidth_poly
theorem span64_poly : PolyTime span64 := mul_poly (const_poly (powTwoW (ones 6))) halfWidth_poly
theorem modulus_poly : PolyTime modulus := add_poly span64_poly (const_poly [true])
theorem numerator_poly : PolyTime numerator :=
  add_poly (add_poly (add_poly mass_poly offset_poly) (const_poly [true])) span64_poly
theorem center_poly : PolyTime center :=
  mul_poly (mul_poly (const_poly (powTwoW (ones 510))) modulus_poly)
    (div_poly numerator_poly modulus_poly)
theorem firstEnd_poly : PolyTime firstEnd := sub_poly center_poly offset_poly
theorem lastEnd_poly : PolyTime lastEnd :=
  sub_poly (add_poly (mul_poly (const_poly [false,true]) center_poly) offset_poly) mass_poly

def ordered (t : Bool) (z : Word) :=
  pairWords (units t false (firstEnd z))
    (inside t z ++ encodeList [units t false (lastEnd z)])

theorem ordered_poly (t : Bool) : PolyTime (ordered t) :=
  pair_poly (units_poly t false firstEnd_poly) (cat_poly (inside_poly t)
    (pair_poly (units_poly t false lastEnd_poly) (const_poly [])))

variable (I : Instance n)

theorem halfWidth_spec : value (halfWidth (NCLWord.encode I)) = Padded.h I.problem := by
  rw [halfWidth,quotient_value,base_spec]
  rfl
theorem offset_spec : value (offset (NCLWord.encode I)) = Padded.A I.problem := by
  rw [offset,subtract_value,product_value,scale_spec,load_spec,halfWidth_spec]
  rfl
theorem span64_spec : value (span64 (NCLWord.encode I)) = 64 * Padded.h I.problem := by
  rw [span64,product_value,powTwoW_eq,value_pw,ones_length,halfWidth_spec]
theorem modulus_spec : value (modulus (NCLWord.encode I)) = 64 * Padded.h I.problem + 1 := by
  rw [modulus,plus,total_value,span64_spec]
  rfl
theorem numerator_spec : value (numerator (NCLWord.encode I)) =
    Padded.M I.problem + Padded.A I.problem + 1 + 64 * Padded.h I.problem := by
  simp only [numerator,plus,total_value,mass_spec,offset_spec,span64_spec]
  rfl
theorem center_spec : value (center (NCLWord.encode I)) = Padded.T I.problem := by
  rw [center,product_value,product_value,quotient_value,powTwoW_eq,value_pw,ones_length,
    modulus_spec,numerator_spec,Padded.T,LoadScale.T]
theorem firstEnd_spec : value (firstEnd (NCLWord.encode I)) = Padded.first I.problem := by
  rw [firstEnd,subtract_value,center_spec,offset_spec]
  rfl
theorem lastEnd_spec : value (lastEnd (NCLWord.encode I)) = Padded.last I.problem := by
  rw [lastEnd,subtract_value,plus,total_value,product_value,center_spec,offset_spec,mass_spec]
  rfl

noncomputable def series (t : Bool) :=
  units t false (firstEnd (NCLWord.encode I)) ::
    (middleList I t ++ [units t false (lastEnd (NCLWord.encode I))])

theorem ordered_spec (t : Bool) : ordered t (NCLWord.encode I) = encodeList (series I t) := by
  rw [ordered,inside_spec,←encodeList_append]
  rfl

theorem first_value {ι : Type} (d : Problem ι) (t : Bool) (x : Word)
    (e : value x = Padded.first d) :
    [value (units t false x)] = values d t [.first] := by
  rw [unit_value,e]
  cases t <;> rfl

theorem last_value {ι : Type} (d : Problem ι) (t : Bool) (x : Word)
    (e : value x = Padded.last d) :
    [value (units t false x)] = values d t [.last] := by
  rw [unit_value,e]
  cases t <;> rfl

theorem series_values (t : Bool) :
    (series I t).map value = values I.problem t (Sequence.order I.problem) := by
  have e : Sequence.order I.problem =
      [.first] ++ (Sequence.middle I.problem ++ [.last]) := rfl
  rw [series,List.map_cons,List.map_append,List.map_cons,List.map_nil,
    middle_spec,e,values_append,values_append,←first_value _ _ _ (firstEnd_spec I),
    ←last_value _ _ _ (lastEnd_spec I)]
  rfl

theorem installed_weights : (series I false).map value =
    (Sequence.order I.problem).map (Padded.w I.problem) := series_values I false

theorem column_weights : (series I true).map value =
    (Chain.column I.problem).map (Chain.halfUnits I.problem) := series_values I true

end Bridge.Emit
