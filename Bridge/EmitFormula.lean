import Bridge.EmitRows

namespace Bridge.Emit
open Complexity SingleCut SingleCut.Marked ConvexUnfolding GateInit
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg (mapWith_spec rangeW rangeW_polyTime)
variable {n : Nat}

theorem drop_head (x : Fin n → Bool) (i : Fin n) :
    ((List.ofFn x).drop (ones i.val).length).headD false = x i := by
  simp [List.head?_drop]

def markSign (w : Word) := !((firstWord w).drop (marked w).length).headD false
def markLit (w : Word) := markSign w :: false :: marked w

theorem markLit_poly : PolyTime markLit :=
  cat_poly (bool_poly (fun i _ => !i) (drop_poly firstWord_polyTime marked_poly)
    (const_poly [])) (cat_poly (const_poly [false]) marked_poly)

theorem markLit_spec (I : Instance n) :
    markLit (NCLWord.encode I) = lit (oldLiteral (I.marked,!(I.start I.marked))) := by
  rw [markLit,markSign,marked_spec,first_spec,drop_head]
  rfl

def control (w : Word) : Word :=
  encodeList [encodeList [[false,true,false],[true,true,true]],
    encodeList [[true,true,false],[false,true,true],markLit w]]

def cnf (w : Word) : Word := control w ++ nodeRows w

theorem control_poly : PolyTime control :=
  pair_poly (const_poly _) (pair_poly (pair_poly (const_poly _) (pair_poly (const_poly _)
    (pair_poly markLit_poly (const_poly [])))) (const_poly []))

theorem cnf_poly : PolyTime cnf := cat_poly control_poly nodeRows_poly

theorem cnf_spec (I : Instance n) : cnf (NCLWord.encode I) = rows I.problem.cnf := by
  rw [cnf,control,markLit_spec,nodeRows_spec,rows,←SectionI.Reg3.encodeList_append]
  rfl

def graphVars := across (fun x => false :: secondWord x) (fun _ => [])
  (fun w => rangeW (ones (firstWord w).length))

def variables (w : Word) : Word := encodeList [[true,false],[true,true]] ++ graphVars w

theorem variables_poly : PolyTime variables :=
  cat_poly (const_poly _) (across_poly (cat_poly (const_poly [false]) secondWord_polyTime)
    (const_poly []) (rangeW_polyTime.comp (repeat_poly true firstWord_polyTime)))

theorem range_fin (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

theorem variables_spec (I : Instance n) :
    variables (NCLWord.encode I) = encodeList (I.problem.variables.map key) := by
  rw [variables,graphVars,across,first_spec,List.length_ofFn,range_spec,
    mapWith_spec,←SectionI.Reg3.encodeList_append,←range_fin]
  simp only [List.map_map,Function.comp_def,secondWord_pair]
  change encodeList _ = encodeList ((Instance.vars n).map key)
  simp [Instance.vars,List.map_map,Function.comp_def,key]

def signs (w : Word) : Word := encodeList [false :: secondWord w,true :: secondWord w]

theorem signs_poly : PolyTime signs :=
  pair_poly (cat_poly (const_poly [false]) secondWord_polyTime)
    (pair_poly (cat_poly (const_poly [true]) secondWord_polyTime) (const_poly []))

theorem signs_key (i : Var n) : signs (pairWords [] (key i)) = row (Digits.labels i) := by
  rw [signs,secondWord_pair]
  rfl

def variableRows := across signs (fun _ => []) variables
def labels := concat signs (fun _ => []) variables
def allRows (w : Word) := cnf w ++ variableRows w

theorem variableRows_poly : PolyTime variableRows :=
  across_poly signs_poly (const_poly []) variables_poly

theorem labels_poly : PolyTime labels := concat_poly signs_poly (const_poly []) variables_poly

theorem allRows_poly : PolyTime allRows := cat_poly cnf_poly variableRows_poly

theorem variableRows_spec (I : Instance n) :
    variableRows (NCLWord.encode I) = rows (I.problem.variables.map Digits.labels) := by
  rw [variableRows,across,variables_spec,mapWith_spec]
  simp only [List.map_map,Function.comp_def,signs_key,rows]

theorem labels_spec (I : Instance n) : labels (NCLWord.encode I) = row I.problem.labels := by
  rw [labels,concat_spec _ _ _ _ _ (variables_spec I),List.flatMap_map,Problem.labels]
  induction I.problem.variables with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,signs_key,row,List.map_append,SectionI.Reg3.encodeList_append] at *
    rw [ih]

theorem allRows_spec (I : Instance n) :
    allRows (NCLWord.encode I) = rows (I.problem.cnf ++ I.problem.variables.map Digits.labels) := by
  rw [allRows,cnf_spec,variableRows_spec,rows_append]

end Bridge.Emit
