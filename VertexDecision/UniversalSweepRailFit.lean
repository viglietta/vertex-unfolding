import VertexDecision.UniversalSweepRail

noncomputable section
namespace VertexDecision.Universal.Fabric.Film
open Flare Trace Tilt
open Trace.Build (follow)
open Lock.Plate (StrictSide Trail)
open scoped Classical
set_option maxHeartbeats 680000
set_option maxRecDepth 4096
set_option Elab.async false

variable {p q : Pt} {e : step p q} {L : ℚ} {flip entry : Bool} {x y : V2}

theorem order (e : step p q) (flip : Bool) (big : 40000 ≤ L) :
    cycle p q flip L =
      (List.finRange 10).reverse.map (fun i => shape e flip L (rev flip i)) := by
  unfold cycle rim
  rw [← List.map_reverse,List.map_map,List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,coord_real e,Stock.base_real]
  exact shift e flip flip (by exact_mod_cast big) i

theorem allowed (e : step p q) (flip entry : Bool) (big : 40000 ≤ L) :
    Trail (Valid e flip entry L) (cycle p q flip L) (shape e flip L (rev flip 9)) := by
  rw [order e flip big]
  have t := next e flip entry big
  cases flip
  · exact ⟨(t 8).swap,(t 7).swap,(t 6).swap,(t 5).swap,(t 4).swap,
      (t 3).swap,(t 2).swap,(t 1).swap,(t 0).swap,(t 9).swap,trivial⟩
  exact ⟨t 0,t 1,t 2,t 3,t 4,t 5,t 6,t 7,t 8,t 9,trivial⟩

theorem prototype (e : step p q) (flip entry : Bool) (big : 40000 ≤ L) :
    PatternFit (cycle p q flip L) 1 (clearance L) (nearby e flip L) (plot e flip entry L) := by
  have w : Lock.Plate.corners (cycle p q flip L) = Set.range (shape e flip L) := coords e flip big
  constructor
  · rw [w]
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [at_pt e big,at_pt e big,print_metric e,one_mul]
  · rw [w,← Set.range_comp,show (real2 ∘ plot e flip entry L) ∘ shape e flip L =
      Fabric.print flip entry L from funext (at_pt e big flip entry)]
    exact broad flip entry big
  · rw [w]
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ t
    rw [at_pt e big,at_pt e big,at_pt e big,print_turn e]
    exact t
  have hd : (cycle p q flip L).head? = some (shape e flip L (rev flip 9)) := by
    rw [order e flip big]
    rfl
  exact fun _ a _ b g => follow (precise e flip big) hd (allowed e flip entry big) a b g

theorem ahead (e : step p q) (flip entry : Bool) (big : 40000 ≤ L)
    (a : x ∈ Lock.Plate.corners (cycle p q flip L))
    (ne : x ≠ real2 (pin p q flip L (entry,none))) :
    (real2 (plot e flip entry L (real2 (pin p q flip L (entry,none))))).1 <
    (real2 (plot e flip entry L x)).1 := by
  rw [cycle,coords e flip big] at a
  obtain ⟨i,rfl⟩ := a
  rw [pin,Function.comp_apply,spot_real e flip big] at ne ⊢
  rw [at_pt e big,at_pt e big]
  exact leftmost flip entry big i (fun t => ne (congrArg _ t))

theorem width (big : (40000:ℝ) ≤ L) : 6/25 < clearance L := by
  have p : 0 < (L:ℝ) := by linarith
  rw [clearance,factor,one_div,lt_inv_mul_iff₀ (by positivity)]
  linarith

end VertexDecision.Universal.Fabric.Film
