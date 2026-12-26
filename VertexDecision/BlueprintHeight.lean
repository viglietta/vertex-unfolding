import VertexDecision.RimContinuity

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Separation

def squeeze3 (d : ℝ) (p : V3) : V3 := (p.1,d*p.2.1,p.2.2)
theorem squeeze_mix (d : ℝ) (a b : V3) (t : ℝ) :
    squeeze3 d (mix a b t) = mix (squeeze3 d a) (squeeze3 d b) t := by
  ext <;> simp [squeeze3,mix]
  ring

theorem high_mix {a b : V3} {h : ℝ} (t : ℝ) (x : a.2.2 = h) (y : b.2.2 = h) :
    (mix a b t).2.2 = h := by
  simp [mix,x,y];ring

namespace Blueprint
variable (f : Blueprint) (d : ℝ)

def scale := {f with
  A := squeeze3 d f.A
  B := squeeze3 d f.B
  C := squeeze3 d f.C
  D := squeeze3 d f.D}

theorem scale_raw (r : ℝ) (x : Knot) : (f.scale d).raw r x = squeeze3 d (f.raw r x) := by
  rcases x with i|i
  · rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl
  rcases (by decide : ∀ i : Row, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) i with
    rfl|rfl|rfl|rfl|rfl <;> simp only [raw,X,Y,Z,U,V,W,scale,wDepth,zDepth,squeeze_mix] <;> rfl

theorem scale_rim (rates : Rates) (depth r : ℝ) (m : Row) (k : Fin 3) :
    (f.scale d).rim rates depth r m k = squeeze3 d (f.rim rates depth r m k) := by
  rw [rim,rim,tip,tip,scale_raw,scale_raw,squeeze_mix]
  rfl

structure High (f : Blueprint) (h : ℝ) : Prop where
  a : f.A.2.2 = h
  b : f.B.2.2 = h
  c : f.mixed = false → f.C.2.2 = h
  d : f.D.2.2 = h

variable {f : Blueprint} {h : ℝ}
theorem High.at_mark (p : f.High h) (j : Row) : (f.mark j).2.2 = h := by
  have w : (f.W 0).2.2 = h := by
    by_cases e : f.mixed = true
    · simp [W,wDepth,e,mix,p.d]
    apply high_mix _ p.d (p.c (by simpa using e))
  have z : (f.Z 0).2.2 = h := by
    by_cases e : f.mixed = true
    · simp [Z,zDepth,e,mix,w]
    apply high_mix _ w (p.c (by simpa using e))
  have u : f.U.2.2 = h := high_mix _ p.d p.a
  have v : f.V.2.2 = h := high_mix _ p.d p.b
  rcases (by decide : ∀ i : Row, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) j with
    rfl|rfl|rfl|rfl|rfl
  · exact high_mix f.cuts.x.val w u
  · exact u
  · exact z
  · exact v
  · exact high_mix f.cuts.y.val w v

theorem High.at_rim (p : f.High h) (rates : Rates) (depth : ℝ) (m : Row) (k : Fin 3) :
    (f.rim rates depth 0 m k).2.2 = h := by
  by_cases e : f.mixed = true ∧ m = 2 ∧ k = 0
  · simpa [rim,tip,clipRate,e,mix,mark] using p.at_mark m
  apply high_mix _ (p.at_mark m)
  have z : ray m k = .inl 2 → m = 2 ∧ k = 0 :=
    (by decide : ∀ m k, ray m k = .inl 2 → m = 2 ∧ k = 0) m k
  cases c : ray m k with
  | inl i =>
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact p.a
    · exact p.b
    exact p.c (by simpa using (show ¬f.mixed = true from fun t => e ⟨t,z c⟩))
  | inr i => exact p.at_mark i

end Blueprint

theorem Pattern.scale_build (p : Pattern) (d : ℝ) (a b c : V3) (z : ℝ) (m : Bool) :
    p.build (squeeze3 d a) (squeeze3 d b) (squeeze3 d c) z m = (p.build a b c z m).scale d := by
  simp only [Pattern.build,Blueprint.scale,Pattern.apex,← squeeze_mix]
  rfl

end VertexDecision.Cap.Patch
