import Bridge.EmitDigits
import ConvexUnfolding.Nets.Registered.WeightsAssembly

namespace Bridge.Emit
open Complexity SingleCut SingleCut.Marked ConvexUnfolding GateInit
open SectionE.RegisteredPairMaps TargetRuntime.BinaryArithmetic
open SectionF.RegisteredListFold (encodeList)
open SectionF.SignedRationalField (productOf totalOf differenceOf productOf_polyTime
  totalOf_polyTime differenceOf_polyTime productOf_spec totalOf_spec differenceOf_spec
  product_value total_value)
open SectionI.Reg3 (sumW sumW_polyTime sumW_value)
variable {n : Nat}

def size := concat (fun _ => [true]) (fun _ => []) (fun w => w)
def len (w : Word) := Controller.field (size w).length (size w).length

theorem size_poly : PolyTime size :=
  concat_poly (const_poly _) (const_poly _) polyTime_id
theorem len_poly' : PolyTime len := len_poly size_poly size_poly

theorem size_spec (xs : List Word) : size (encodeList xs) = ones xs.length := by
  rw [size,concat_spec _ _ _ _ xs rfl]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,ih,List.length_cons,ones,ones,List.replicate_succ]
    rfl

theorem len_spec (xs : List Word) : value (len (encodeList xs)) = xs.length := by
  rw [len,size_spec,ones_length,value_field _ _ Nat.lt_two_pow_self]

def low := concat (digit (fun w => size (secondWord w))) (fun _ => []) cnf
def high := concat (fun _ => Controller.field 4 1) (fun _ => []) variables
def target (w : Word) := low w ++ (high w ++ len (variables w))
def slack := concat (digit (fun w => (size (secondWord w)).tail)) (fun _ => []) cnf
def total (w : Word) := sumW (weights w)

theorem low_poly : PolyTime low :=
  concat_poly (digit_poly (polyTime_comp size_poly secondWord_polyTime)) (const_poly []) cnf_poly

theorem high_poly : PolyTime high :=
  concat_poly (const_poly (Controller.field 4 1)) (const_poly []) variables_poly

theorem target_poly : PolyTime target :=
  cat_poly low_poly (cat_poly high_poly (polyTime_comp len_poly' variables_poly))

theorem slack_poly : PolyTime slack :=
  concat_poly (digit_poly (tail_poly (size_poly.comp secondWord_polyTime))) (const_poly _) cnf_poly

theorem total_poly : PolyTime total := by
  unfold total
  exact polyTime_comp (g:=sumW) (f:=weights) sumW_polyTime weights_poly

variable (I : Instance n)

theorem total_spec : value (total (NCLWord.encode I)) = I.problem.W := by
  rw [total,weights_spec,sumW_value,weightList_values]
  rfl

theorem low_spec : low (NCLWord.encode I) = code (I.problem.cnf.map List.length) := by
  rw [low,concat_spec _ _ _ _ _ (cnf_spec I),code]
  simp only [List.flatMap_map,digit,secondWord_pair,row,size_spec,ones_length,List.length_map]

theorem high_spec :
    high (NCLWord.encode I) = code (I.problem.variables.map (fun _ => 1)) := by
  rw [high,concat_spec _ _ _ _ _ (variables_spec I),code,List.flatMap_map,List.flatMap_map]

theorem target_spec : value (target (NCLWord.encode I)) = I.problem.target := by
  rw [target,low_spec,high_spec,variables_spec,code_value,code_value,len_spec,List.length_map]
  · rfl
  · simp
  · intro d hd
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hd
    exact Nat.lt_of_le_of_lt (I.problem.width C hC) (by decide)

theorem slack_spec : value (slack (NCLWord.encode I)) = I.problem.Y := by
  have eq : slack (NCLWord.encode I) = code (I.problem.cnf.map (fun C => C.length-1)) := by
    rw [slack,concat_spec _ _ _ _ _ (cnf_spec I),code]
    simp only [List.flatMap_map,digit,secondWord_pair,List.length_tail,row,size_spec,
      ones_length,List.length_map]
  rw [eq,Problem.Y,Slots.total,←List.append_nil (code _),code_value]
  · rfl
  · intro d hd
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hd
    have := I.problem.width C hC
    omega

def width := productOf (fun _ => Controller.field 7 101)
  (totalOf (totalOf (totalOf (fun _ => [true]) target) total) slack)

def load := totalOf (differenceOf (productOf (fun z => len (labels z)) width) total) target

theorem width_poly : PolyTime width :=
  productOf_polyTime _ _ (const_poly _) (totalOf_polyTime _ _ (totalOf_polyTime _ _
    (totalOf_polyTime _ _ (const_poly _) target_poly) total_poly) slack_poly)

theorem load_poly : PolyTime load :=
  totalOf_polyTime _ _ (differenceOf_polyTime _ _
    (productOf_polyTime _ _ (polyTime_comp len_poly' labels_poly) width_poly) total_poly) target_poly

theorem width_spec : value (width (NCLWord.encode I)) = I.problem.B := by
  simp only [width,productOf_spec,product_value,totalOf_spec,total_value,
    target_spec,total_spec,slack_spec]
  rfl

theorem load_spec : value (load (NCLWord.encode I)) = I.problem.U := by
  rw [load,totalOf_spec,total_value,differenceOf_spec,subtract_value,productOf_spec,
    product_value,labels_spec,row,len_spec,List.length_map,width_spec,total_spec,target_spec]
  rfl

end Bridge.Emit
