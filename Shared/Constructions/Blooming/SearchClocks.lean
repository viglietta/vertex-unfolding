import Blooming.SearchLink
import ConvexUnfolding.Nets.Registered.Composition

namespace Bloom.Search.Binary.Driver
open Bridge Complexity ConvexUnfolding SectionE.RegisteredPairMaps
open SingleCut SectionI.Reg
open TargetRuntime.BinaryArithmetic (value)

def width (w : Word) := List.replicate (parse w).1 true
def cells (w : Word) := width w ++ [false,false]

theorem width_time : PolyTime width := by
  refine polyTime_congr (fun w => ?_) (polyTime_comp (g:=unaryClampW)
    unaryClampW_polyTime (GateInit.pair_poly firstWord_polyTime polyTime_id))
  rw [unaryClampW_spec,width]
  change List.replicate (min (value (firstWord w)) w.length) true =
    List.replicate (min (Controller.value (firstWord w)) w.length) true
  rw [GateInit.conv]

theorem cells_time : PolyTime cells :=
  GateInit.cat_poly width_time (GateInit.const_poly _)

theorem width_length (w : Word) : (width w).length = (parse w).1 := List.length_replicate
theorem cells_length (w : Word) : (cells w).length = (parse w).1+2 := by
  rw [cells,List.length_append,width_length]; rfl

theorem fixed_time (v : Word) :
    PolyTime (fun w => Controller.field ((parse w).1+2) (value v)) := by
  refine polyTime_congr (fun _ => ?_) (GateInit.field_poly cells_time (GateInit.const_poly v))
  rw [cells_length]

theorem count_time :
    PolyTime (fun w => Controller.field ((parse w).1+2) (parse w).1) := by
  refine polyTime_congr (fun _ => ?_) (GateInit.len_poly cells_time width_time)
  rw [cells_length,width_length]

theorem zero_time : PolyTime (fun w => Controller.field ((parse w).1+2) 0) := fixed_time []

theorem mask_time (b : Bool) :
    PolyTime (fun w => Controller.field ((parse w).1+2)
      (Masks.pack (parse w).1 (fun _ => b))) := by
  refine polyTime_congr (fun _ => ?_) (GateInit.cat_poly
    (GateInit.repeat_poly b width_time) (GateInit.const_poly [false,false]))
  simp [width_length, GateInit.mask_field, Bridge.hinges]

theorem start_time : PolyTime start := by
  open GateInit in
    refine polyTime_congr (fun _ => ?_) (cat_poly zero_time
      (cat_poly count_time (cat_poly zero_time (cat_poly (mask_time false) (mask_time true)))))
  simp only [start,initial,Controller.encode,Space.code,Space.frameCode,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]
  rfl

def finished (b : Bool) (w : Word) :=
  Controller.encode (m := (parse w).1) (.done b, [])

theorem finished_time (b : Bool) : PolyTime (finished b) := by
  have two : PolyTime (fun w => Controller.field ((parse w).1+2) 2) := fixed_time [false,true]
  have bit : PolyTime (fun w => Controller.field ((parse w).1+2) b.toNat) := by
    cases b
    · exact zero_time
    · exact fixed_time [true]
  open GateInit in
    refine polyTime_congr (fun _ => ?_) (cat_poly two (cat_poly bit
      (cat_poly zero_time (cat_poly zero_time zero_time))))
  simp only [finished,Controller.encode,Space.code,Space.frameCode,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]

theorem output_time : PolyTime (fun p => (output (firstWord p) (secondWord p)).toList) := by
  have atEnd (b : Bool) := GateInit.eq_poly secondWord_polyTime
    ((finished_time b).comp firstWord_polyTime)
  open GateInit in
    refine polyTime_congr (fun p => ?_) (cond_poly (atEnd true) (const_poly [true])
      (cond_poly (atEnd false) (const_poly [false]) (const_poly [])))
  simp only [List.headD_cons,decide_eq_true_eq,Function.comp_def,finished,←Controller.halt_iff,output]
  cases Controller.halt (parse (firstWord p)).1 (secondWord p) with
  | none => rfl
  | some b => cases b <;> rfl

theorem upper (P : RealProcedure) (m : Mode)
    (issue : PolyTime (fun p => prompt m (firstWord p) (secondWord p)))
    (resume : ∀ b, PolyTime (fun p => next m (firstWord p) (secondWord p) b)) :
    Target.Member m :=
  transfer (feasibility P m) ⟨start_time,output_time,issue,resume⟩

end Bloom.Search.Binary.Driver
