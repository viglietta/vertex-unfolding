import Bridge.EmitFormula

namespace Bridge.Emit
open Complexity SingleCut SingleCut.Marked ConvexUnfolding GateInit
open SectionE.RegisteredPairMaps TargetRuntime.BinaryArithmetic
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg (mapWith_spec)
variable {n : Nat}

def tally (h : Word → Word) := concat h firstWord secondWord
def matchLit (w : Word) : Word := if decide (secondWord w = firstWord w) then [true] else []
def digit (h : Word → Word) (w : Word) : Word := Controller.field 4 (h w).length
def code (ds : List Nat) : Word := ds.flatMap (Controller.field 4)

theorem tally_poly {h : Word → Word} (hh : PolyTime h) : PolyTime (tally h) :=
  concat_poly hh firstWord_polyTime secondWord_polyTime

theorem matchLit_poly : PolyTime matchLit :=
  cond_poly (eq_poly secondWord_polyTime firstWord_polyTime) (const_poly [true]) (const_poly [])

theorem digit_poly {h : Word → Word} (hh : PolyTime h) : PolyTime (digit h) :=
  len_poly (const_poly (ones 4)) hh

theorem tally_spec (h : Word → Word) (ctx : Word) (xs : List Word) :
    tally h (pairWords ctx (encodeList xs)) = xs.flatMap (fun x => h (pairWords ctx x)) := by
  rw [tally,concat_spec _ _ _ _ xs (secondWord_pair ..),firstWord_pair]

theorem match_spec (l k : Lit (Var n)) :
    matchLit (pairWords (lit l) (lit k)) = if k = l then [true] else [] := by
  simp [matchLit,show lit k = lit l ↔ k = l from ⟨lit_inj,congrArg lit⟩]

theorem count_spec_lit (l : Lit (Var n)) (C : Clause (Var n))
    [DecidablePred (fun k => k = l)] :
    (tally matchLit (pairWords (lit l) (row C))).length = Digits.count (fun k => k = l) C := by
  rw [row,tally_spec,List.flatMap_map,Digits.count]
  induction C with
  | nil => rfl
  | cons k C ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    by_cases e : k = l <;> simp [match_spec,e,Nat.add_comm]

theorem value_field (i b : Nat) (ok : i < 2^b) : value (Controller.field b i) = i := by
  rw [←conv,Controller.value_field b i ok]

theorem code_value (ds : List Nat) (high : Word) (bound : ∀ d ∈ ds, d < 16) :
    value (code ds ++ high) = Digits.number ds (value high) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [code,List.flatMap_cons,List.append_assoc,value_append,
      value_field d 4 (bound _ (by simp)),Controller.length_field,Digits.number]
    rw [code] at ih
    rw [ih (fun i hi => bound _ (List.mem_cons_of_mem _ hi))]

def weightWord (w : Word) : Word :=
  concat (digit (tally matchLit)) secondWord firstWord w ++ [true]

theorem weightWord_poly : PolyTime weightWord :=
  cat_poly (concat_poly (digit_poly (tally_poly matchLit_poly))
    secondWord_polyTime firstWord_polyTime) (const_poly [true])

theorem weightWord_spec (F : CNF (Var n)) (l : Lit (Var n))
    (bound : ∀ C ∈ F, C.length ≤ 5) :
    value (weightWord (pairWords (rows F) (lit l))) = Weights.rowWeight F l := by
  classical
  letI : DecidableEq (Var n) := fun x y => Classical.propDecidable (x = y)
  rw [weightWord,rows,concat_spec _ _ _ _ (F.map row) (firstWord_pair ..),secondWord_pair,
    List.flatMap_map,Weights.rowWeight]
  simp only [digit,count_spec_lit]
  have eq := code_value (F.map (Digits.count (fun k => k = l))) [true] (by
    intro d hd
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hd
    exact Nat.lt_of_le_of_lt (Digits.count_le _ _) (Nat.lt_of_le_of_lt (bound C hC) (by decide)))
  rw [code,List.flatMap_map] at eq
  exact eq

def weights := across weightWord allRows labels

theorem weights_poly : PolyTime weights := across_poly weightWord_poly allRows_poly labels_poly

def weightList (I : Instance n) : List Word := I.problem.labels.map
  (fun l => weightWord (pairWords (allRows (NCLWord.encode I)) (lit l)))

theorem weights_spec (I : Instance n) : weights (NCLWord.encode I) = encodeList (weightList I) := by
  rw [weights,across,labels_spec,row,mapWith_spec,List.map_map]
  rfl

theorem weight_spec (I : Instance n) (l : Lit (Var n)) :
    value (weightWord (pairWords (allRows (NCLWord.encode I)) (lit l))) = I.problem.weight l := by
  rw [allRows_spec]
  apply weightWord_spec
  intro C hC
  rcases List.mem_append.mp hC with h|h
  · exact I.problem.width C h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp [Digits.labels]

theorem weightList_values (I : Instance n) :
    (weightList I).map value = I.problem.labels.map I.problem.weight := by
  simp only [weightList,List.map_map,Function.comp_def,weight_spec]

end Bridge.Emit
