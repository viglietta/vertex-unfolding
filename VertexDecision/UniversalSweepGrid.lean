import VertexDecision.UniversalSweepRegular

noncomputable section
namespace VertexDecision.Universal.Regular.Space
open Flare
open Lock.Plate (StrictSide Perimeter Trail)
open Trace.Build (Leads follow)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option Elab.async false
open scoped Classical
variable {a b c e : Mode} {δ r : ℝ} {x y : V2}

theorem piece (q : ScalarQ δ) (h : x ∈ part δ a) : rational2 x := by
  have f (j : Fin 4) : rational2 (Narrow.profile δ j) := by
    fin_cases j <;> simp only [Narrow.profile] <;> scalar_closure
  have g (r : Bool) (j : Fin 4) : rational2 (Narrow.side δ r j) := by
    cases r
    · exact f j
    exact ⟨(f _).1.neg,(f _).2⟩
  cases a with
  | none =>
    obtain rfl : x = pin := List.mem_singleton.mp h
    unfold pin; scalar_closure
  | some t =>
    simp only [part,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> exact g _ _

theorem rational (q : ScalarQ δ) (M : Mask)
    (x : V2) (hx : x ∈ Lock.Plate.corners (rim δ M)) : rational2 x := by
  change x ∈ outline δ M at hx
  rw [contour] at hx
  obtain ⟨x,h,rfl⟩ := hx
  have t {z : V2} (r : rational2 z) : rational2 (turn z) := ⟨r.2.neg,r.1⟩
  apply rational2.sub _ (by unfold pin; scalar_closure)
  change x ∈ region δ (M 0) (M 1) (M 2) (M 3) at h
  rcases mem.mp h with a|⟨x,k,rfl⟩|⟨x,k,rfl⟩|⟨x,k,rfl⟩
  · exact piece q a
  · exact t (piece q k)
  · exact t (t (piece q k))
  exact t (t (t (piece q k)))

theorem prototype (s : Small δ) (q : ScalarQ δ) (M : Mask) (i : Fin 4) :
    PatternFit (rim δ M) 1 1 (budget M) (Lens.applyTo (-axis i)) :=
  (fits s M i).fit (rational q M)

theorem ahead (s : Small δ) (q : ScalarQ δ) (M : Mask) (i : Fin 4)
    (hx : x ∈ outline δ M) (ne : x ≠ contact i) :
    (Tilt.real2 (Lens.applyTo (-axis i) (contact i))).1 <
    (Tilt.real2 (Lens.applyTo (-axis i) x)).1 := by
  have p : contact i ∈ outline δ M := move_point (point δ M i)
  have f (y : V2) (e : y ∈ outline δ M) :
      Tilt.real2 (Lens.applyTo (-axis i) y) = lens (-axis i) y :=
    Lens.convert (Lens.exact_lens (fits s M i).1 (rational q M y e))
  rw [f _ p,f _ hx]
  exact pinned s i x hx ne

end VertexDecision.Universal.Regular.Space
