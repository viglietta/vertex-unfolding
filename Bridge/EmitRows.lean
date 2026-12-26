import Bridge.EmitRead
import ConvexUnfolding.Nets.Registered.RegTools

namespace Bridge.Emit
open Complexity SingleCut SingleCut.Marked ConvexUnfolding GateInit
open SectionE.RegisteredPairMaps SectionF.RegisteredIteration
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg (mapWith mapWith_polyTime mapWith_spec flatW flatW_polyTime catMapW_spec
  rangeW rangeW_spec rangeW_polyTime)

variable {n : Nat} {h f g : Word → Word}

def across (h f g : Word → Word) (w : Word) := mapWith h (pairWords (f w) (g w))
def concat (h f g : Word → Word) (w : Word) := flatW (across h f g w)

theorem across_poly (hh : PolyTime h) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (across h f g) := (mapWith_polyTime _ hh).comp (pair_poly hf hg)

theorem concat_poly (hh : PolyTime h) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (concat h f g) := flatW_polyTime.comp (across_poly hh hf hg)

theorem concat_spec (h f g : Word → Word) (w : Word) (xs : List Word)
    (eq : g w = encodeList xs) :
    concat h f g w = xs.flatMap (fun x => h (pairWords (f w) x)) := by
  rw [concat,across,eq,mapWith_spec,flatW,catMapW_spec,List.flatMap_map]

theorem range_spec (i : Nat) : rangeW (ones i) = encodeList ((List.range i).map ones) :=
  rangeW_spec i

abbrev Var (n : Nat) := Sum (Fin n) Bool

def key : Var n → Word
  | .inl i => false :: ones i.val
  | .inr b => [true,b]

def lit (l : Lit (Var n)) : Word := l.2 :: key l.1
def row (C : Clause (Var n)) : Word := encodeList (C.map lit)
def rows (F : CNF (Var n)) : Word := encodeList (F.map row)

theorem key_inj {x y : Var n} (e : key x = key y) : x = y := by
  cases x <;> cases y <;> simp [key] at e ⊢
  · exact Fin.ext (by simpa using congrArg List.length e)
  · exact e

theorem lit_inj {x y : Lit (Var n)} (e : lit x = lit y) : x = y := by
  have eq := List.cons.inj e
  exact Prod.ext (key_inj eq.2) eq.1

theorem rows_append (F G : CNF (Var n)) : rows (F ++ G) = rows F ++ rows G := by
  rw [rows,List.map_append,SectionI.Reg3.encodeList_append]
  rfl

def readLit (w : Word) : Word := w.headD false :: false :: amount w.tail

theorem readLit_poly : PolyTime readLit :=
  cat_poly (head_poly polyTime_id) (cat_poly (const_poly [false])
    (amount_poly.comp (tail_poly polyTime_id)))

@[simp] theorem readLit_spec (l : Lit (Fin n)) (w : Word) :
    readLit (NCLWord.literal l ++ w) = lit (oldLiteral l) := by
  simp [readLit,NCLWord.literal,lit,oldLiteral,key]

def triple (a b c : Word) : Word := encodeList [encodeList [a,b,c]]
def double (a b c : Word) : Word := encodeList [encodeList [a,b],encodeList [a,c]]

theorem triple_poly {k : Word → Word} (hf : PolyTime f) (hg : PolyTime g) (hk : PolyTime k) :
    PolyTime (fun w => triple (f w) (g w) (k w)) :=
  pair_poly (pair_poly hf (pair_poly hg (pair_poly hk (const_poly [])))) (const_poly [])

theorem double_poly {k : Word → Word} (hf : PolyTime f) (hg : PolyTime g) (hk : PolyTime k) :
    PolyTime (fun w => double (f w) (g w) (k w)) :=
  pair_poly (pair_poly hf (pair_poly hg (const_poly [])))
    (pair_poly (pair_poly hf (pair_poly hk (const_poly []))) (const_poly []))

def readNode (w : Word) : Word :=
  let a := readLit w.tail
  let b := readLit (skipLit w.tail)
  let c := readLit (skipLit (skipLit w.tail))
  if w.headD false then double a b c else triple a b c

theorem readNode_poly : PolyTime readNode := by
  have a := readLit_poly.comp (tail_poly polyTime_id)
  have b := readLit_poly.comp (skipLit_poly.comp (tail_poly polyTime_id))
  have c := readLit_poly.comp (skipLit_poly.comp (skipLit_poly.comp (tail_poly polyTime_id)))
  exact cond_poly polyTime_id (double_poly a b c) (triple_poly a b c)

theorem readNode_spec (v : Node (Fin n)) (w : Word) :
    readNode (NCLWord.node v ++ w) = rows ((clauses v).map (List.map oldLiteral)) := by
  cases v <;> simp [readNode,NCLWord.node,List.append_assoc,clauses] <;> rfl

def atNode (w : Word) : Word := readNode (iterateWord skipNode w)

theorem atNode_poly : PolyTime atNode :=
  readNode_poly.comp (iterateWord_polyTime_of_nonexpanding _ skipNode_poly skipNode_bound)

theorem emit_nodes (vs : List (Node (Fin n))) :
    (List.range vs.length).flatMap (fun i =>
      atNode (pairWords (vs.flatMap NCLWord.node) (ones i))) =
      rows ((formula vs).map (List.map oldLiteral)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    simp only [atNode,iterateWord_pair,ones_length,iter_zero,List.flatMap_cons,
      readNode_spec,iter_succ,skipNode_spec,formula,List.map_append,rows_append] at ih ⊢
    rw [ih]

def nodeRows := concat atNode body (fun w => rangeW (count w))

theorem nodeRows_poly : PolyTime nodeRows :=
  concat_poly atNode_poly body_poly (rangeW_polyTime.comp count_poly)

theorem nodeRows_spec (I : Instance n) :
    nodeRows (NCLWord.encode I) = rows ((formula I.nodes).map (List.map oldLiteral)) := by
  rw [nodeRows,concat_spec _ _ _ _ _ (by rw [count_spec,range_spec]),body_spec,List.flatMap_map]
  exact emit_nodes _

end Bridge.Emit
