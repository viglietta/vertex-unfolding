import VertexDecision.PricedGrid

namespace VertexDecision.Scan
open Flare Cap Cap.Pins Tilt

variable {U K R : Type} [DecidableEq U] [DecidableEq K] [DecidableEq R]
  (A : Pins U K R) (es : List K) (M : R → P2) (F : U → P2) (all : ∀ i, i ∈ es)
  [Fintype K] [Fintype U] [Fintype R] (rank : Plates.Belt R ≃ Fin (4*Fintype.card R))
  (d : ℚ)

def gridAt : Dyadic.Layout R (4*Fintype.card R) :=
  ⟨fun x => Tilt.project (projection A es M F d x),fun x => (projection A es M F d x).2.2,
   A.along,A.along.symm,fun x => A.along.symm (hop A es x),advance A es,rank⟩

omit [Fintype U] in
theorem gridAt_zero : gridAt A es M F rank 0 = grid A es M F rank := rfl

include all

theorem gridAt_ok : (gridAt A es M F rank d).Valid A (A.view M F d) (A.solid M F d) := by
  have e := projected A es M F all d
  exact ⟨fun x => (e x).1,fun x => congrArg (fun w => w.2.2) (e x).2,rfl,rfl,
    funext (fun x => congrArg A.along.symm (congrFun (hop_eq A es all) x)),advance_eq A es all⟩

omit [DecidableEq R] [Fintype R] in
theorem projected_bottom (x : A.Bottom) :
    let z := projection A es M F d x.val
    A.view M F d x = real2 (Tilt.project z) ∧ A.solid M F d x = real3 (Tilt.compress d z) := by
  have e := projected A es M F all d x.val
  rwa [A.keep_point] at e

omit all in
theorem compile_eq (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    (C : R → P2) (n b : ℕ) :
    let T := compile A r k C M F n b
    let h := baseBits n b
    let N := 1500*(h+Fintype.card R+Fintype.card U+1)
    let z := grid A (order k) M F (numbering r)
    T.parameters A = z.program A N T.head.H T.head.ε := by
  intro T h N z
  unfold Bundle.parameters
  have e : (T.offset:ℝ) = ((2^(Jet.bits N):ℝ)⁻¹)^3 := by
    change ((Dyadic.tol (Jet.bits N)^3:ℚ):ℝ) = _
    rw [Rat.cast_pow,Dyadic.tol_cast]
  rw [e]
  rfl

end VertexDecision.Scan
