import VertexDecision.UniversalCompactGap
import VertexDecision.UniversalCompactEnvelope

noncomputable section
namespace VertexDecision.Universal.Compact
open Flare Regular
open Lock.Plate (StrictSide Perimeter Trail Along)
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
set_option Elab.async false

variable {d : ℝ} {M : Mask} {i : Fin 4} {x y : V2}


open Regular.Space

theorem fits_cut (s : Regular.Small d) (h : Good M i) (k : Fin 4) :
    Lens.Fits (cut d i) 1 1 (Space.budget M) (-Regular.axis k) := by
  refine ⟨?_,?_,zero_lt_one,⟨1,zero_lt_one,width_cut d i,by simp⟩,zero_lt_one,?_⟩
  · fin_cases k <;> norm_num [Regular.axis,spin,turn] <;> scalar_closure
  · fin_cases k <;> norm_num [Regular.axis,sq2,dot2,spin,turn]
  have tr : Trail (fun a b => |dot2 (-Regular.axis k) a - dot2 (-Regular.axis k) b| <
      min (Space.budget M a) (Space.budget M b)) (cut d i) (liftPt i (apex d)) := by
    unfold cut
    rw [List.map_map]
    apply Trail.map (move ∘ spin i) _ (room s)
    intro x y t
    rcases carry h t with z|⟨z,l,r⟩
    · exact (span k z).trans_le (le_min (reserve M _).1 (reserve M _).1)
    simpa only [Function.comp_apply,Space.budget,move,sub_add_cancel,ite_eq_left l,ite_eq_left r,
      min_self] using (span k z)
  exact fun _ hx _ hy g => Trace.Build.follow (drawn s i) rfl tr hx hy g

theorem perim (s : Regular.Small d) (M : Mask) : Perimeter (rim d M) := by
  unfold rim
  cases choice M with
  | none => exact Regular.shifted s
  | some j => exact drawn s j

theorem fits (s : Regular.Small d) (M : Mask) (k : Fin 4) :
    Lens.Fits (rim d M) 1 1 (Space.budget M) (-Regular.axis k) := by
  unfold rim
  cases g : choice M with
  | none => exact Space.fits s M k
  | some j => exact fits_cut s (chosen g) k

theorem rational (q : ScalarQ d) (M : Mask) (x : V2)
    (hx : x ∈ Lock.Plate.corners (rim d M)) : rational2 x := by
  unfold rim at hx
  cases g : choice M with
  | none =>
    rw [g] at hx
    exact Space.rational q M x hx
  | some j =>
    rw [g] at hx
    rcases subset (chosen g) hx with e|a
    · rw [e]
      fin_cases j <;> simp only [move,spin,turn,apex,rise,pin] <;> scalar_closure
    exact Space.rational q M x a

theorem prototype (s : Regular.Small d) (q : ScalarQ d) (M : Mask) (k : Fin 4) :
    PatternFit (rim d M) 1 1 (Space.budget M) (Lens.applyTo (-Regular.axis k)) :=
  (fits s M k).fit (rational q M)

theorem ahead (s : Regular.Small d) (q : ScalarQ d) (M : Mask) (k : Fin 4)
    (hx : x ∈ Lock.Plate.corners (rim d M)) (ne : x ≠ Regular.contact k) :
    (Tilt.real2 (Lens.applyTo (-Regular.axis k) (Regular.contact k))).1 <
    (Tilt.real2 (Lens.applyTo (-Regular.axis k) x)).1 := by
  have f (y : V2) (e : y ∈ Lock.Plate.corners (rim d M)) :
      Tilt.real2 (Lens.applyTo (-Regular.axis k) y) = lens (-Regular.axis k) y :=
    Lens.convert (Lens.exact_lens (fits s M k).1 (rational q M y e))
  rw [f _ (pin_at d M k),f _ hx]
  change dot2 (-Regular.axis k) (Regular.contact k) < dot2 (-Regular.axis k) x
  unfold rim at hx
  cases g : choice M with
  | none =>
    rw [g] at hx
    exact Space.pinned s k x hx ne
  | some j =>
    rw [g] at hx
    rcases subset (chosen g) hx with e|a
    · rw [e]
      have z := inside s j
      generalize spin j (apex d) = v at *
      simp only [Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, max_lt_iff, abs_lt] at z
      fin_cases k <;> norm_num [dot2,Regular.axis,spin,move,Regular.contact,pin,turn] <;> linarith
    exact Space.pinned s k x a ne

end VertexDecision.Universal.Compact
