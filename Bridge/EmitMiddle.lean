import Bridge.EmitBlocks

namespace Bridge.Emit
open Complexity SingleCut ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg (rangeW rangeW_polyTime mapWith_spec)
open SectionI.Reg3 (encodeList_append sumW sumW_value sumW_polyTime)
variable {n : Nat}

def padTail (t : Bool) := across firstWord (fun z => pad t (context z))
  (fun z => rangeW (ones (surplus z).length))

def inside (t : Bool) (z : Word) :=
  concat (applyBlock (litBlock t)) context weights z ++
  (concat (applyBlock (ordinaryBlock t)) context slots z ++ padTail t z)

def mass (z : Word) := sumW (inside false z)

theorem padTail_poly (t : Bool) : PolyTime (padTail t) :=
  across_poly firstWord_polyTime (polyTime_comp (g:=pad t) (pad_poly t) context_poly)
    (polyTime_comp (g:=rangeW) rangeW_polyTime (repeat_poly true surplus_poly))

theorem inside_poly (t : Bool) : PolyTime (inside t) :=
  cat_poly (concat_poly (litBlock_poly t) context_poly weights_poly)
    (cat_poly (concat_poly (ordinaryBlock_poly t) context_poly slots_poly) (padTail_poly t))

theorem mass_poly : PolyTime mass :=
  polyTime_comp (g:=sumW) (f:=inside false) sumW_polyTime (inside_poly false)

theorem emit_flat {α : Type} (f : α → List Word) (xs : List α) :
    xs.flatMap (fun x => encodeList (f x)) = encodeList (xs.flatMap f) := by
  simpa only [List.map_id] using encode_flat id f xs

variable (I : Instance n) (t : Bool)

abbrev Lit (n : Nat) := Marked.Lit (Var n)
abbrev Item (I : Instance n) := Slots.Item I.problem.cnf
noncomputable abbrev Pad (I : Instance n) := Fin (Padded.s I.problem)

def literalPart (l : Lit n) := litBlock t (context (NCLWord.encode I))
  (weightWord (pairWords (allRows (NCLWord.encode I)) (lit l)))

def itemPart (j : Item I) := ordinaryBlock t (context (NCLWord.encode I)) (slot j.val)
def filler := pad t (context (NCLWord.encode I))

def matrix (ls : List (Lit n)) (js : List (Item I)) (k : Nat) :=
  ls.flatMap (literalPart I t) ++
    (js.flatMap (itemPart I t) ++ List.replicate (k - (ls.length + js.length)) (filler I t))

noncomputable def middleList := matrix I t I.problem.labels (Slots.items I.problem.cnf)
  (Padded.s I.problem)

theorem padTail_spec :
    padTail t (NCLWord.encode I) = encodeList
      (List.replicate (Padded.s I.problem - Padded.groupCount I.problem) (filler I t)) := by
  rw [padTail,across,surplus_spec,range_spec,mapWith_spec]
  simp only [firstWord_pair,List.map_const',List.length_map,List.length_range]
  rfl

theorem inside_spec : inside t (NCLWord.encode I) = encodeList (middleList I t) := by
  rw [inside,concat_spec _ _ _ _ _ (weights_spec I),concat_spec _ _ _ _ _ (slots_spec I),
    weightList,List.flatMap_map,List.flatMap_map,padTail_spec]
  simp only [applyBlock,firstWord_pair,secondWord_pair]
  rw [emit_flat,emit_flat,←encodeList_append,←encodeList_append]
  rfl

noncomputable def arrange (ps : List (Pad I)) (ls : List (Lit n)) (js : List (Item I)) :
    List (Padded.Point I.problem) :=
  Sequence.interleave (ps.map Plan.Vertex.spacer)
    (ls.map (fun l => [.P l,.Q l,.Y l]) ++ js.map (fun j => [.ordinary j]))

theorem extra_values (ps : List (Pad I)) :
    (List.replicate ps.length (filler I t)).map value =
      values I.problem t (ps.map Plan.Vertex.spacer) := by
  induction ps with
  | nil => cases t <;> rfl
  | cons i ps ih =>
    rw [List.length_cons,List.replicate_succ,List.map_cons,ih,List.map_cons]
    change [value (filler I t)] ++ values I.problem t (ps.map Plan.Vertex.spacer) = values I.problem t
      ([.spacer i] ++ ps.map Plan.Vertex.spacer)
    rw [values_append,filler,pad_value I t i]

theorem ordinary_values (ps : List (Pad I)) (js : List (Item I)) (enough : js.length ≤ ps.length) :
    (matrix I t [] js ps.length).map value = values I.problem t (arrange I ps [] js) := by
  induction js generalizing ps with
  | nil =>
    have e : arrange I ps [] [] = ps.map Plan.Vertex.spacer := by
      cases ps <;> rfl
    rw [e]
    exact extra_values I t ps
  | cons j js ih =>
    cases ps with
    | nil => simp at enough
    | cons i ps =>
      have eq : arrange I (i::ps) [] (j::js) =
          [.spacer i,.ordinary j] ++ arrange I ps [] js := by rfl
      have small := ih ps (by simpa using enough)
      rw [eq,values_append,←ordinary_value,←small]
      simp only [matrix,List.flatMap_nil,List.nil_append,List.flatMap_cons,List.length_nil,
        List.length_cons,Nat.zero_add,Nat.succ_sub_succ,List.append_assoc,List.map_append,itemPart]

theorem middle_values (ps : List (Pad I)) (ls : List (Lit n)) (js : List (Item I))
    (enough : ls.length + js.length ≤ ps.length) :
    (matrix I t ls js ps.length).map value = values I.problem t (arrange I ps ls js) := by
  induction ls generalizing ps with
  | nil => exact ordinary_values I t ps js (by simpa using enough)
  | cons l ls ih =>
    cases ps with
    | nil => simp at enough
    | cons i ps =>
      have eq : arrange I (i::ps) (l::ls) js =
          [.spacer i,.P l,.Q l,.Y l] ++ arrange I ps ls js := by rfl
      simp only [List.length_cons] at enough
      have small := ih ps (by omega)
      rw [eq,values_append,←literal_value,←small]
      simp only [matrix,List.flatMap_cons,List.length_cons,Nat.succ_add,Nat.succ_sub_succ,
        List.append_assoc,List.map_append,literalPart]

theorem middle_spec :
    (middleList I t).map value = values I.problem t (Sequence.middle I.problem) := by
  have h := (Padded.sizes I.problem).1
  unfold Padded.groupCount at h
  have e := middle_values I t (List.finRange (Padded.s I.problem)) I.problem.labels
    (Slots.items I.problem.cnf) (by rw [List.length_finRange]; omega)
  rw [List.length_finRange] at e
  exact e

theorem mass_spec : value (mass (NCLWord.encode I)) = Padded.M I.problem := by
  have sums {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
    induction h with
    | nil => rfl
    | cons a _ ih => simp [ih]
    | swap => simp only [List.sum_cons]; omega
    | trans _ _ ab bc => exact ab.trans bc
  rw [mass,inside_spec,sumW_value,middle_spec,←Padded.middle]
  exact sums ((Sequence.middle_perm I.problem).map (Padded.w I.problem))

end Bridge.Emit
