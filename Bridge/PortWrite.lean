import Bridge.PortWriteScan

namespace Bridge.PortWrite
open Complexity SingleCut SingleCut.Marked ConvexUnfolding GateInit Emit
open SectionE.RegisteredPairMaps SectionF.RegisteredIteration
open SectionI.Reg (rangeW rangeW_polyTime)

def readOr (w : Word) : Word :=
  let v := secondWord w
  let p := after v
  let a := scanLit p
  let b := if v.tail.headD false then scanLit (skipLit p) else a
  let c := if v.tail.headD false && v.tail.tail.headD false then
    scanLit (skipLit (skipLit p)) else b
  [false] ++ (a ++ (b ++ c))

theorem readOr_poly : PolyTime readOr := by
  have hp := after_poly.comp secondWord_polyTime
  have ht := tail_poly secondWord_polyTime
  have ha := scanLit_poly.comp hp
  have hb := cond_poly ht (scanLit_poly.comp (skipLit_poly.comp hp)) ha
  have hc := cond_poly (bool_poly (· && ·) ht (tail_poly ht))
    (scanLit_poly.comp (skipLit_poly.comp (skipLit_poly.comp hp))) hb
  exact cat_poly (const_poly [false]) (cat_poly ha (cat_poly hb hc))

theorem literal_spec (F : SAT.CNF) (l : SAT.Literal) (hl : l.var < n F) :
    NCLWord.literal (port F l) = SAT.encodeLiteral l := by
  simp only [NCLWord.literal,port,Nat.mod_eq_of_lt hl,SAT.encodeLiteral,numeral]

theorem readOr_spec (F : SAT.CNF) (h : Good F) (c : SAT.Clause) (hc : c ∈ F)
    (tail : Word) :
    readOr (pairWords [] (SAT.encodeClause c ++ tail)) = NCLWord.node (node F c) := by
  have p := fun l hl => literal_spec F l (below F hc l hl)
  rcases cases_width c (h.1 c hc) (h.2 c hc) with ⟨a,rfl⟩|⟨a,b,rfl⟩|⟨a,b,d,rfl⟩
  · simp only [readOr,secondWord_pair,unwrap,count2,SAT.writeValues,List.append_assoc,
      scanLit_spec,node,NCLWord.node,p a (by simp)]
    rfl
  · simp only [readOr,secondWord_pair,unwrap,count2,count3,SAT.writeValues,List.append_assoc,
      advanceLit,scanLit_spec,node,NCLWord.node,p a (by simp),p b (by simp)]
    rfl
  · simp only [readOr,secondWord_pair,unwrap,count2,count3,SAT.writeValues,List.append_assoc,
      advanceLit,scanLit_spec,node,NCLWord.node,p a (by simp),p b (by simp),p d (by simp)]
    rfl

def unit (w : Word) : Word :=
  if (secondWord w).tail.headD false then []
  else if decide (scanLit (after (secondWord w)) = firstWord w) then [true] else []

theorem unit_poly : PolyTime unit :=
  cond_poly (tail_poly secondWord_polyTime) (const_poly [])
    (cond_poly (eq_poly (scanLit_poly.comp (after_poly.comp secondWord_polyTime))
      firstWord_polyTime) (const_poly [true]) (const_poly []))

theorem code_eq (a b : SAT.Literal) :
    SAT.encodeLiteral a = SAT.encodeLiteral b ↔ a = b := by
  refine ⟨fun eq => ?_,congrArg SAT.encodeLiteral⟩
  have q := SAT.readLiteral_encodeLiteral a []
  rw [eq,SAT.readLiteral_encodeLiteral] at q
  exact (congrArg Prod.fst (Option.some.inj q)).symm

def hit (i : Nat) (c : SAT.Clause) : Word := if c = [ThreeSAT.pos i] then [true] else []

theorem unit_spec (i : Nat) (F : SAT.CNF) (h : Good F) (c : SAT.Clause) (hc : c ∈ F)
    (tail : Word) :
    unit (pairWords (SAT.encodeLiteral (ThreeSAT.pos i)) (SAT.encodeClause c ++ tail)) =
      hit i c := by
  rcases cases_width c (h.1 c hc) (h.2 c hc) with ⟨a,rfl⟩|⟨a,b,rfl⟩|⟨a,b,d,rfl⟩ <;>
    simp only [unit,firstWord_pair,secondWord_pair,count2,unwrap,SAT.writeValues,
      List.append_assoc,scanLit_spec] <;> simp [hit,code_eq]

theorem hit_spec (i : Nat) (F : SAT.CNF) :
    (F.flatMap (hit i)).headD false = start F i := by
  induction F with
  | nil => simp [start]
  | cons c cs ih =>
    by_cases hc : c = [ThreeSAT.pos i]
    · subst c; simp [start,hit]
    · rw [List.flatMap_cons,show hit i c = [] by simp [hit,hc],List.nil_append,ih]
      simp [start,Ne.symm hc]

def bit (w : Word) := [(scan unit
  (pairWords ([true] ++ (secondWord w ++ [false])) (firstWord w))).headD false]

theorem bit_poly : PolyTime bit :=
  head_poly (polyTime_comp (g:=scan unit) (scan_poly unit_poly)
    (pair_poly (cat_poly (const_poly [true]) (cat_poly secondWord_polyTime (const_poly [false])))
      firstWord_polyTime))

theorem bit_spec (F : SAT.CNF) (h : Good F) (i : Nat) :
    bit (pairWords (SAT.encode F) (ones i)) = [start F i] := by
  have hi : [true] ++ (ones i ++ [false]) = SAT.encodeLiteral (ThreeSAT.pos i) := by
    rw [SAT.encodeLiteral,numeral]
    rfl
  rw [bit,firstWord_pair,secondWord_pair,hi,scan_spec _ _ _ F h (unit_spec i F h),hit_spec]

def initialBits := concat bit (fun w => w) (fun w => rangeW (ones (w.length+1)))

theorem initialBits_poly : PolyTime initialBits := by
  have e : PolyTime (fun w : Word => ones (w.length+1)) := by
    simp only [ones,List.replicate_succ]
    exact cat_poly (const_poly [true]) (repeat_poly true polyTime_id)
  exact concat_poly bit_poly polyTime_id (rangeW_polyTime.comp e)

theorem initialBits_spec (F : SAT.CNF) (h : Good F) :
    initialBits (SAT.encode F) = List.ofFn (fun i : Fin (n F) => start F i.val) := by
  rw [initialBits,concat_spec _ _ _ _ _ (by rw [range_spec]),List.flatMap_map]
  simp only [bit_spec F h]
  have step (xs : List Nat) : xs.flatMap (fun i => [start F i]) = xs.map (start F) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [step]
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,List.length_ofFn,n]
  · intro i hi hj
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]

def orWord (w : Word) := scan readOr (pairWords [] w)

theorem orWord_poly : PolyTime orWord :=
  polyTime_comp (g:=scan readOr) (scan_poly readOr_poly) (pair_poly (const_poly []) polyTime_id)

theorem orWord_spec (F : SAT.CNF) (h : Good F) :
    orWord (SAT.encode F) = (nodes F).flatMap NCLWord.node := by
  rw [orWord,nodes,List.flatMap_map]
  exact scan_spec readOr [] _ F h (readOr_spec F h)

def writer (w : Word) :=
  pairWords (initialBits w) ([false] ++ ((amount w ++ [false]) ++ orWord w))

theorem writer_poly : PolyTime writer :=
  pair_poly initialBits_poly (cat_poly (const_poly [false])
    (cat_poly (cat_poly amount_poly (const_poly [false])) orWord_poly))

theorem writer_spec (F : SAT.CNF) (h : Good F) (ok : SAT.evalCNF (start F) F = true) :
    writer (SAT.encode F) = NCLWord.encode (input F h ok) := by
  have cnt : amount (SAT.encode F) = ones F.length := by
    rw [SAT.encode,SAT.writeList,numeral,amount_unary]
  rw [writer,cnt,initialBits_spec F h,orWord_spec F h,NCLWord.encode]
  simp only [input,nodes,List.length_map]
  rfl

end Bridge.PortWrite
