import Bridge.EmitTarget

namespace Bridge.Emit
open Complexity SingleCut SingleCut.Marked ConvexUnfolding GateInit
open SectionE.RegisteredPairMaps TargetRuntime.BinaryArithmetic
open SectionF.RegisteredListFold (encodeList nthWord nthWord_polyTime nthWord_spec)
open SectionI.Reg (mapWith_spec rangeW rangeW_polyTime)
open SectionI.Reg3 (powTwoW powTwoW_eq powTwoW_polyTime value_pw)
variable {n : Nat}

def slot (p : Nat × Nat) := pairWords (ones p.1) (ones p.2)
def atRow := across (fun w => w) secondWord
    (fun w => rangeW (size (nthWord w)).tail)

theorem atRow_poly : PolyTime atRow :=
  across_poly polyTime_id secondWord_polyTime (polyTime_comp rangeW_polyTime
    (tail_poly (polyTime_comp size_poly nthWord_polyTime)))

def enumerate (F : Word) : Word := concat atRow (fun x => x) (fun x => rangeW (size x)) F
def slots (z : Word) := enumerate (cnf z)

theorem enumerate_poly : PolyTime enumerate :=
  concat_poly atRow_poly polyTime_id (polyTime_comp rangeW_polyTime size_poly)
theorem slots_poly : PolyTime slots := polyTime_comp (f:=cnf) (g:=enumerate) enumerate_poly cnf_poly

def arity (F : CNF (Var n)) (j : Nat) := (F.getD j []).length - 1

theorem get_row (F : CNF (Var n)) (j : Nat) :
    nthWord (pairWords (rows F) (ones j)) = row (F.getD j []) := by
  rw [rows,nthWord_spec,ones_length,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases F[j]? <;> rfl

theorem atRow_spec (F : CNF (Var n)) (j : Nat) :
    atRow (pairWords (rows F) (ones j)) =
      encodeList ((List.range (arity F j)).map (fun i => slot (j,i))) := by
  rw [atRow,across,get_row,secondWord_pair,row,size_spec,List.length_map,
    show ∀ k, (ones k).tail = ones (k-1) from fun k => by
      cases k <;> simp [ones,List.replicate_succ]]
  rw [range_spec,mapWith_spec,List.map_map]
  rfl

def positions (F : CNF (Var n)) : List (Nat × Nat) :=
  (List.range F.length).flatMap (fun j => (List.range (arity F j)).map (fun i => (j,i)))

theorem positions_spec (F : CNF (Var n)) : positions F = Slots.labels F := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    rw [positions,List.length_cons,List.range_succ_eq_map,List.flatMap_cons,
      List.flatMap_map,Slots.labels,←ih,positions,List.map_flatMap]
    simp [arity,List.getD_eq_getElem?_getD,Function.comp_def,Slots.shift]

theorem encode_flat {α : Type} (f : α → Word) {β : Type} (g : β → List α) (xs : List β) :
    xs.flatMap (fun x => encodeList ((g x).map f)) = encodeList ((xs.flatMap g).map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,
      SectionI.Reg3.encodeList_append,ih]

theorem enumerate_spec (F : CNF (Var n)) :
    enumerate (rows F) = encodeList ((Slots.labels F).map slot) := by
  have eq : rangeW (size (rows F)) = encodeList ((List.range F.length).map ones) := by
    rw [rows,size_spec,List.length_map,range_spec]
  rw [enumerate,concat_spec _ _ (fun x => rangeW (size x)) (rows F) _ eq,
    List.flatMap_map,←positions_spec,positions,
    ←encode_flat]
  simp only [atRow_spec,List.map_map,Function.comp_def]

theorem slots_spec (I : Instance n) :
    slots (NCLWord.encode I) =
      encodeList ((Slots.items I.problem.cnf).map (fun j => slot j.val)) := by
  rw [slots,cnf_spec,enumerate_spec,Slots.items]
  have h := congrArg (List.map slot) (List.attach_map_subtype_val (Slots.labels I.problem.cnf))
  rw [List.map_map] at h
  exact congrArg encodeList h.symm

def slotWeight (w : Word) : Word :=
  let i := firstWord w
  powTwoW (i ++ i ++ i ++ i)

theorem slotWeight_poly : PolyTime slotWeight :=
  polyTime_comp (g:=powTwoW) powTwoW_polyTime
    (cat_poly (cat_poly (cat_poly firstWord_polyTime firstWord_polyTime) firstWord_polyTime)
      firstWord_polyTime)

theorem slotWeight_spec {F : CNF (Var n)} (j : Slots.Item F) :
    value (slotWeight (slot j.val)) = Slots.weight j := by
  simp only [slotWeight,slot,firstWord_pair,powTwoW_eq,value_pw,List.length_append,ones_length,
    Slots.weight]
  rw [show j.val.1+j.val.1+j.val.1+j.val.1 = 4*j.val.1 by omega,Nat.pow_mul]

end Bridge.Emit
