import Bridge.GateBitFull
import Bridge.Execution

namespace Bridge.GateInit

open Complexity ConvexUnfolding Complexity.StackProgram
open SectionE.RegisteredPairMaps SectionE.RegisteredBooleanWords
open SectionF.RegisteredSelection SectionG.PaddedAssembly SectionG.HullIndexing
open TargetRuntime.BinaryArithmetic
variable {f g c : Word → Word}

theorem cat_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => f w ++ g w) := by
  refine polyTime_congr (fun w => ?_) (polyTime_comp (g:=appendWord)
    appendWord_polyTime (pairWith_polyTime f g hf hg))
  exact appendWord_pair _ _

theorem const_poly (v : Word) : PolyTime (fun _ : Word => v) := constWord_polyTime v

theorem pair_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => pairWords (f w) (g w)) := pairWith_polyTime _ _ hf hg

theorem drop_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => (f w).drop (g w).length) :=
  polyTime_congr (fun _ => dropBits_spec _ _)
    (polyTime_comp (g:=dropBits) dropBits_polyTime (pair_poly hf hg))

theorem take_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => (f w).take (g w).length) :=
  polyTime_congr (fun _ => takeBits_spec _ _)
    (polyTime_comp (g:=takeBits) takeBits_polyTime (pair_poly hf hg))

theorem cond_poly (hc : PolyTime c) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => if (c w).headD false then f w else g w) :=
  polyTime_congr (condWord_spec c f g) (condWord_polyTime c f g hc hf hg)

theorem bool_poly (truth : Bool → Bool → Bool) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => [truth ((f w).headD false) ((g w).headD false)]) :=
  polyTime_congr (combine_spec truth f g) (combine_polyTime truth f g hf hg)

theorem map_poly (op : Bool → Bool) (hf : PolyTime f) :
    PolyTime (fun w => (f w).map op) := by
  have p : PolyTime (PairArithmetic.wordFunction (fun _ b => b.map op)) := by
    apply PairArithmetic.wordFunction_polyTime
      (StackWords.copyMap (1 : Fin 7) 0 2 (op false) (op true))
      StackWords.copyMapEncoding _ (fun L => 5*L+6)
      (((PolynomialBound.constant 5).mul PolynomialBound.identity).add (PolynomialBound.constant 6))
    intro L a b le
    have hh := StackWords.exec_copyMap (1:Fin 7) 0 2 (by decide) (by decide)
      (by decide) (op false) (op true) (StackPair.unpacked a b) rfl
    have eq : StackWords.mapBit (op false) (op true) = op := by
      funext i
      cases i <;> rfl
    refine ⟨a.length+5*b.length+6,_,by omega,hh,?_⟩
    rw [StackMachine.set_same,eq]
    rfl
  exact polyTime_congr (fun _ => PairArithmetic.wordFunction_pair _ _ _)
    (polyTime_comp (g:=PairArithmetic.wordFunction (fun _ b => b.map op)) p
      (pair_poly (const_poly []) hf))

theorem repeat_poly (b : Bool) (hf : PolyTime f) :
    PolyTime (fun w => List.replicate (f w).length b) := by
  refine polyTime_congr (fun w => ?_) (map_poly (fun _ => b) hf)
  generalize f w = x
  induction x with
  | nil => rfl
  | cons i x ih => simp [List.replicate_succ,ih]

theorem conv (x : Word) : Controller.value x = value x := by
  induction x with
  | nil => rfl
  | cons i x ih =>
    rw [Controller.value,value,ih]
    cases i <;> rfl

theorem field_value (x : Word) : Controller.field x.length (value x) = x := by
  induction x with
  | nil => rfl
  | cons i x ih =>
    have bitBound : bit i ≤ 1 := by cases i <;> decide
    rw [List.length_cons,value,Controller.field,
      show (bit i + 2*value x)/2 = value x by omega, ih]
    congr 1
    cases i <;> simp [bit] <;> omega

theorem same (a b : Word) :
    (decide (a.length = b.length) && decide (value a = value b)) = decide (a = b) := by
  rw [Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨l,h⟩
    exact (field_value a).symm.trans (by rw [h,l,field_value])
  · rintro rfl
    exact ⟨rfl,rfl⟩

theorem eq_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => [decide (f w = g w)]) := by
  refine polyTime_congr (fun w => ?_) (bool_poly (· && ·)
    (SectionG.RouteCheck.eqW_polyTime f g hf hg) (eqNatW_polyTime f g hf hg))
  simp only [SectionG.RouteCheck.eqW_spec,eqNatW_spec,List.headD_cons,same]

theorem field_zero (n : Nat) : Controller.field n 0 = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Controller.field,List.replicate_succ,ih]

theorem pad_field (input : Word) (k : Nat) :
    (input ++ List.replicate k false).take k = Controller.field k (value input) := by
  induction k generalizing input with
  | zero => simp [Controller.field]
  | succ k ih =>
    cases input with
    | nil => simp [value,field_zero]
    | cons b input =>
      have bitBound : bit b ≤ 1 := by cases b <;> decide
      rw [List.cons_append,List.take_succ_cons,Controller.field,value,
        show (bit b + 2*value input)/2 = value input by omega]
      congr 1
      · cases b <;> simp [bit] <;> omega
      · rw [List.replicate_succ',←List.append_assoc,List.take_append_of_le_length
          (by simp),ih]

theorem field_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => Controller.field (f w).length (value (g w))) :=
  polyTime_congr (fun _ => pad_field _ _)
    (take_poly (cat_poly hg (repeat_poly false hf)) hf)

theorem len_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => Controller.field (f w).length (g w).length) := by
  refine polyTime_congr (fun _ => ?_)
    (field_poly hf (polyTime_comp (g:=binOf) binOf_polyTime hg))
  rw [binOf_value]

end Bridge.GateInit
