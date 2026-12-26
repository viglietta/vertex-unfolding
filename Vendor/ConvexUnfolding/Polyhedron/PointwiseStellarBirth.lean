module

public import ConvexUnfolding.Polyhedron.PointwiseStellarValues

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
The actual literal stellar split preserves full pointwise plane geometry. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.PointwiseStellarBirth
open Lean.Grind
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionB.RationalCircuitIdentities
open ConvexUnfolding.SectionC.DividedDifference
open ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.LiteralStellarScalar
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.LiteralStellarHistory
open ConvexUnfolding.SectionC.PointwiseEvaluation
open ConvexUnfolding.SectionC.PointwiseStellarValues
open ConvexUnfolding.SectionC.StellarHistoryJet (Birth)

 theorem slope_plane (R T A Z v l r : Rat)
    (hZ : Z≠0) (hv : v=2*T*A/Z) (hr : r=R*v*l) : r*Z=2*R*T*A*l := by
  grind

theorem apex_cycle (f : PointwiseStellarAlgebra.Facet) (l0 l1 l2 r : Rat) :
    PointwiseStellarAlgebra.apex (PointwiseStellarAlgebra.cycle f) l1 l2 l0 r=
      PointwiseStellarAlgebra.apex f l0 l1 l2 r := by
  apply q3_ext <;> unfold PointwiseStellarAlgebra.apex PointwiseStellarAlgebra.cycle <;> grind

theorem birthPoint_value (u : Rat) (f : EFacet) (b : Birth) :
    let v0 := value u (side0 f b).slope
    let v1 := value u (side1 f b).slope
    let v2 := value u (side2 f b).slope
    let S := inverseSlopeSum v0 v1 v2
    (birthPoint f b).value u=PointwiseStellarAlgebra.apex (f.value u)
      ((1/v0)/S) ((1/v1)/S) ((1/v2)/S) (b.relief/S) := by
  exact apex_value u f.p0 f.p1 f.p2 _ _ _ b.relief

/-- All side-plane and unit-normal facts concern ordinary values of the literal
AST. Every nonzero divisor needed by the geometric proof follows from actual
partial evaluation of the emitted apex. No pointwise correctness field is used. -/
theorem split_pointwise (s : Rat) (f : EFacet) (b : Birth)
    (hf : PointwiseStellarAlgebra.Good s (f.value (s*s)))
    (hp : (birthPoint f b).DefinedAt (s*s)) :
    ∀ g, g∈split f b → PointwiseStellarAlgebra.Good s (g.value (s*s)) := by
  let u := s*s
  let F := f.value u
  let v0 := value u (side0 f b).slope
  let v1 := value u (side1 f b).slope
  let v2 := value u (side2 f b).slope
  let T0 := value u (side0 f b).T
  let T1 := value u (side1 f b).T
  let T2 := value u (side2 f b).T
  let Z0 := value u (side0 f b).Z
  let Z1 := value u (side1 f b).Z
  let Z2 := value u (side2 f b).Z
  let S := inverseSlopeSum v0 v1 v2
  let l0 := (1/v0)/S
  let l1 := (1/v1)/S
  let l2 := (1/v2)/S
  let r := b.relief/S
  have hA := apex_defined u f.p0 f.p1 f.p2 (side0 f b).slope (side1 f b).slope
    (side2 f b).slope b.relief hp
  have hz0 : Z0≠0 := (scalar_slope_defined u b.b0 b.relief (area f) f.normal
    (f.p2.sub f.p1) hA.2.2.2.1).1
  have hz1 : Z1≠0 := (scalar_slope_defined u b.b1 b.relief (area f) f.normal
    (f.p0.sub f.p2) hA.2.2.2.2.1).1
  have hz2 : Z2≠0 := (scalar_slope_defined u b.b2 b.relief (area f) f.normal
    (f.p1.sub f.p0) hA.2.2.2.2.2.1).1
  have hS : S≠0 := by
    have h := hA.2.2.2.2.2.2.2.2.2
    rw [inverseSum_value] at h
    exact h
  have hs := side_plane_solve v0 v1 v2 b.relief hA.2.2.2.2.2.2.1
    hA.2.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.2.1 hS
  change l0+l1+l2=1 ∧ r=b.relief*v0*l0 ∧ r=b.relief*v1*l1 ∧ r=b.relief*v2*l2 at hs
  have hv0 : v0=2*T0*PointwiseStellarAlgebra.area F/Z0 := by
    rw [← PointwiseEvaluation.area_value]
    exact scalar_slope u b.b0 b.relief (area f) f.normal (f.p2.sub f.p1)
  have hv1 : v1=2*T1*PointwiseStellarAlgebra.area F/Z1 := by
    rw [← PointwiseEvaluation.area_value]
    exact scalar_slope u b.b1 b.relief (area f) f.normal (f.p0.sub f.p2)
  have hv2 : v2=2*T2*PointwiseStellarAlgebra.area F/Z2 := by
    rw [← PointwiseEvaluation.area_value]
    exact scalar_slope u b.b2 b.relief (area f) f.normal (f.p1.sub f.p0)
  have hZ0 : Z0=PointwiseStellarAlgebra.sideZ u (sub3 F.p2 F.p1) F.normal b.relief T0 := by
    have h := scalar_Z u b.b0 b.relief (area f) f.normal (f.p2.sub f.p1)
    rw [PointwiseEvaluation.E3.sub_value] at h
    exact h
  have hZ1 : Z1=PointwiseStellarAlgebra.sideZ u (sub3 F.p0 F.p2) F.normal b.relief T1 := by
    have h := scalar_Z u b.b1 b.relief (area f) f.normal (f.p0.sub f.p2)
    rw [PointwiseEvaluation.E3.sub_value] at h
    exact h
  have hZ2 : Z2=PointwiseStellarAlgebra.sideZ u (sub3 F.p1 F.p0) F.normal b.relief T2 := by
    have h := scalar_Z u b.b2 b.relief (area f) f.normal (f.p1.sub f.p0)
    rw [PointwiseEvaluation.E3.sub_value] at h
    exact h
  have hplane0 := slope_plane b.relief T0 (PointwiseStellarAlgebra.area F) Z0 v0 l0 r hz0 hv0 hs.2.1
  have hplane1 := slope_plane b.relief T1 (PointwiseStellarAlgebra.area F) Z1 v1 l1 r hz1 hv1 hs.2.2.1
  have hplane2 := slope_plane b.relief T2 (PointwiseStellarAlgebra.area F) Z2 v2 l2 r hz2 hv2 hs.2.2.2
  rw [hZ0] at hplane0 hz0
  rw [hZ1] at hplane1 hz1
  rw [hZ2] at hplane2 hz2
  have hg0 := PointwiseStellarAlgebra.child_good s F b.relief T0 l0 l1 l2 r hf hs.1 hplane0 hz0
  have hf1 := PointwiseStellarAlgebra.cycle_good s F hf
  have hf2 := PointwiseStellarAlgebra.cycle_good s _ hf1
  have hl1 : l1+l2+l0=1 := by have h := hs.1; grind
  have hl2 : l2+l0+l1=1 := by have h := hs.1; grind
  have hp1 : r*PointwiseStellarAlgebra.sideZ u (sub3 F.p0 F.p2) F.normal b.relief T1=
      2*b.relief*T1*PointwiseStellarAlgebra.area (PointwiseStellarAlgebra.cycle F)*l1 := by
    rw [PointwiseStellarAlgebra.cycle_area]
    exact hplane1
  have hp2 : r*PointwiseStellarAlgebra.sideZ u (sub3 F.p1 F.p0) F.normal b.relief T2=
      2*b.relief*T2*PointwiseStellarAlgebra.area (PointwiseStellarAlgebra.cycle (PointwiseStellarAlgebra.cycle F))*l2 := by
    rw [PointwiseStellarAlgebra.cycle_area,PointwiseStellarAlgebra.cycle_area]
    exact hplane2
  have hg1 := PointwiseStellarAlgebra.child_good s _ b.relief T1 l1 l2 l0 r hf1 hl1 hp1 hz1
  have hg2 := PointwiseStellarAlgebra.child_good s _ b.relief T2 l2 l0 l1 r hf2 hl2 hp2 hz2
  have happ : (birthPoint f b).value u=PointwiseStellarAlgebra.apex F l0 l1 l2 r := birthPoint_value u f b
  have hn0 : (side0 f b).normal.value u=stellarSide u (sub3 F.p2 F.p1) F.normal b.relief T0 := by
    have h := scalar_normal u b.b0 b.relief (area f) f.normal (f.p2.sub f.p1)
    rw [PointwiseEvaluation.E3.sub_value] at h
    exact h
  have hn1 : (side1 f b).normal.value u=stellarSide u (sub3 F.p0 F.p2) F.normal b.relief T1 := by
    have h := scalar_normal u b.b1 b.relief (area f) f.normal (f.p0.sub f.p2)
    rw [PointwiseEvaluation.E3.sub_value] at h
    exact h
  have hn2 : (side2 f b).normal.value u=stellarSide u (sub3 F.p1 F.p0) F.normal b.relief T2 := by
    have h := scalar_normal u b.b2 b.relief (area f) f.normal (f.p1.sub f.p0)
    rw [PointwiseEvaluation.E3.sub_value] at h
    exact h
  intro g hgm
  simp only [split,List.mem_cons,List.not_mem_nil,or_false] at hgm
  rcases hgm with rfl | rfl | rfl
  · change PointwiseStellarAlgebra.Good s ⟨f.p1.value u,f.p2.value u,(birthPoint f b).value u,(side0 f b).normal.value u⟩
    rw [happ,hn0]
    exact hg0
  · change PointwiseStellarAlgebra.Good s ⟨f.p2.value u,f.p0.value u,(birthPoint f b).value u,(side1 f b).normal.value u⟩
    rw [happ,hn1]
    have hcy := apex_cycle F l0 l1 l2 r
    simp only [PointwiseStellarAlgebra.child,hcy] at hg1
    exact hg1
  · change PointwiseStellarAlgebra.Good s ⟨f.p0.value u,f.p1.value u,(birthPoint f b).value u,(side2 f b).normal.value u⟩
    rw [happ,hn2]
    have hcy := apex_cycle F l0 l1 l2 r
    have hcy2 := apex_cycle (PointwiseStellarAlgebra.cycle F) l1 l2 l0 r
    rw [hcy] at hcy2
    simp only [PointwiseStellarAlgebra.child,hcy2] at hg2
    exact hg2

end ConvexUnfolding.SectionC.PointwiseStellarBirth
