import Bridge.GateInitTools

namespace Bridge.GateInit

open Complexity ConvexUnfolding SectionE.RegisteredPairMaps SingleCut Wire TotalSpace
open TargetRuntime.BinaryArithmetic

def rebuild (w : Word) : Word :=
  Binary.encode (firstWord w) (firstWord (secondWord w)) (secondWord (secondWord w))

theorem rebuild_poly : PolyTime rebuild :=
  pair_poly firstWord_polyTime
    (pair_poly (polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime)
      (polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime))

theorem unpacked (w : Word) : (Binary.unpack w).isSome = true ↔ w = rebuild w := by
  constructor
  · intro h
    obtain ⟨⟨bits,a,b⟩,eq⟩ := Option.isSome_iff_exists.mp h
    rw [Binary.exact_input eq]
    simp [rebuild,Binary.encode]
  · intro h
    rw [h]
    simp only [rebuild,Binary.unpack_encode,Option.isSome_some]

theorem has_poly : PolyTime (fun w => [(Binary.unpack w).isSome]) := by
  refine polyTime_congr (fun w => ?_) (eq_poly polyTime_id rebuild_poly)
  rw [show decide (w = rebuild w) = (Binary.unpack w).isSome by
      rw [Bool.eq_iff_iff,decide_eq_true_eq,unpacked]]

theorem project {p : Word → Word} {v : Word × Word × Word → Word} (hp : PolyTime p)
    (empty : v ([],[],[]) = [])
    (eq : ∀ b x y, p (Binary.encode b x y) = v (b,x,y)) :
    PolyTime (fun w => v (fields w)) := by
  refine polyTime_congr (fun w => ?_) (cond_poly has_poly hp (const_poly []))
  unfold fields
  cases e : Binary.unpack w with
  | none => simp [empty]
  | some q =>
    obtain ⟨b,x,y⟩ := q
    rw [Binary.exact_input e]
    exact eq b x y

theorem base_poly : PolyTime base :=
  project (v:=Prod.fst) firstWord_polyTime rfl (fun _ _ _ => firstWord_pair _ _)

theorem start_poly : PolyTime (fun w => (fields w).2.1) :=
  project (v:=fun p => p.2.1)
    (polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime)
    rfl (fun _ _ _ => by rw [Binary.encode,secondWord_pair,firstWord_pair])

theorem end_poly : PolyTime (fun w => (fields w).2.2) :=
  project (v:=fun p => p.2.2)
    (polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime)
    rfl (fun _ _ _ => by rw [Binary.encode,secondWord_pair,secondWord_pair])

def width (w : Word) := base w ++ (base w ++ base w)
def cells (w : Word) := width w ++ [false,false]

theorem width_poly : PolyTime width := cat_poly base_poly (cat_poly base_poly base_poly)
theorem cells_poly : PolyTime cells := cat_poly width_poly (const_poly _)

@[simp] theorem width_eq (w : Word) : (width w).length = Width (base w) := by
  simp only [width,List.length_append,Width]
  omega

@[simp] theorem cells_eq (w : Word) : (cells w).length = Width (base w) + 2 := by
  rw [cells,List.length_append,width_eq]
  rfl

theorem framed_poly : PolyTime (fun w => [decide (Framed w)]) := by
  refine polyTime_congr (fun w => ?_) (bool_poly (· && ·) has_poly
    (bool_poly (· && ·) (SectionG.RouteCheck.eqW_polyTime _ _ start_poly width_poly)
      (SectionG.RouteCheck.eqW_polyTime _ _ end_poly width_poly)))
  simp only [List.headD_cons,SectionG.RouteCheck.eqW_spec,width_eq]
  congr 1

def ok (r : Rule) (w : Word) : Bool :=
  decide (Framed w) && (Verifier.padded r (base w) (fields w).2.1 &&
    Verifier.padded r (base w) (fields w).2.2)

theorem ok_poly (r : Rule) : PolyTime (fun w => [ok r w]) := by
  refine polyTime_congr (fun w => ?_) (bool_poly (· && ·) framed_poly
    (bool_poly (· && ·)
      (polyTime_comp (g:=GateBit.query r) (GateBit.poly r) (pair_poly base_poly start_poly))
      (polyTime_comp (g:=GateBit.query r) (GateBit.poly r) (pair_poly base_poly end_poly))))
  simp only [ok,List.headD_cons,GateBit.spec]

theorem zero_poly : PolyTime (fun w => Controller.field (Width (base w)+2) 0) := by
  refine polyTime_congr (fun w => ?_) (repeat_poly false cells_poly)
  rw [cells_eq,field_zero]

theorem width_field_poly : PolyTime (fun w => Controller.field (Width (base w)+2) (Width (base w))) := by
  refine polyTime_congr (fun w => ?_) (len_poly cells_poly width_poly)
  rw [cells_eq,width_eq]

theorem fixed_poly (x : Word) :
    PolyTime (fun w => Controller.field (Width (base w)+2) (value x)) := by
  refine polyTime_congr (fun w => ?_) (field_poly cells_poly (const_poly x))
  rw [cells_eq]

def done (b : Bool) (w : Word) :=
  Controller.encode (m := Width (base w)) (.done b, [])

theorem done_poly (b : Bool) : PolyTime (done b) := by
  have hb : PolyTime (fun w => Controller.field (Width (base w)+2) b.toNat) := by
    cases b
    · exact zero_poly
    · exact fixed_poly [true]
  have ht : PolyTime (fun w => Controller.field (Width (base w)+2) 2) :=
    fixed_poly [false,true]
  refine polyTime_congr (fun _ => ?_) (cat_poly ht (cat_poly hb (cat_poly zero_poly
    (cat_poly zero_poly zero_poly))))
  simp only [done,Controller.encode,Space.code,Space.frameCode,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]

theorem mask_field {m : Nat} (a : Masks.Mask m) :
    Controller.field (m+2) (Masks.pack m a) = (hinges a).map Bool.not ++ [false,false] := by
  induction m with
  | zero => simp [Masks.pack,hinges,field_zero,List.replicate_succ]
  | succ n ih =>
    let v : Masks.Mask n := fun j => a j.succ
    have eq : hinges a = (!(a 0)) :: hinges v := by
      rw [hinges,List.ofFn_succ]
      rfl
    have hb := (a 0).toNat_le
    rw [eq,Masks.pack,Controller.field,
      show (2*Masks.pack n v + (a 0).toNat)/2 = Masks.pack n v by omega,
      ih v,List.map_cons,List.cons_append,Bool.not_not]
    congr 1
    cases a 0 <;> simp <;> omega

def firstState (w : Word) :=
  let n := Width (base w)
  Controller.field (n+2) 0 ++
    (Controller.field (n+2) n ++
    (Controller.field (n+2) 0 ++
    (((fields w).2.1.map Bool.not ++ [false,false]) ++
     ((fields w).2.2.map Bool.not ++ [false,false]))))

theorem firstState_poly : PolyTime firstState :=
  cat_poly zero_poly (cat_poly width_field_poly (cat_poly zero_poly (cat_poly
    (cat_poly (map_poly Bool.not start_poly) (const_poly _))
    (cat_poly (map_poly Bool.not end_poly) (const_poly _)))))

theorem initial_eq (r : Rule) (w : Word) :
    Execution.initialCode r w = if ok r w then firstState w else done false w := by
  unfold Execution.initialCode start ok
  by_cases good : Framed w
  · simp only [good,decide_true,Bool.true_and,ite_true,Decision.start,test,
      Binary.write good.2.1,Binary.write good.2.2]
    split
    · simp only [firstState,Controller.encode,Space.code,Space.frameCode,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,mask_field,Binary.write good.2.1,Binary.write good.2.2]
    · rfl
  · simp only [good,decide_false,Bool.false_and,Bool.false_eq_true,ite_false]
    rfl

theorem initial_poly (r : Rule) : PolyTime (Execution.initialCode r) :=
  polyTime_congr (fun w => (initial_eq r w).symm)
    (cond_poly (ok_poly r) firstState_poly (done_poly false))

def boot (r : Rule) (w : Word) : Word := pairWords w (Execution.initialCode r w)

theorem boot_poly (r : Rule) : PolyTime (boot r) := pair_poly polyTime_id (initial_poly r)

end Bridge.GateInit
