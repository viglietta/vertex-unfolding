module

public import ConvexUnfolding.Input.HullDimension
public import ConvexUnfolding.Development.LinearFeasibility

/-!
# Finite strict separation in three dimensions

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0

Coordinate elimination constructs a separating functional from exclusion of
the origin from an ordinary finite convex hull. Every eliminated row is proved
to be a positive multiple of an actual hull point. No successful hull scan or
separation oracle is a hypothesis.
-/

@[expose] public section
namespace ConvexUnfolding.FiniteSeparation

open Lean.Grind Std RationalArea SupportingFaces FiniteHullGenerators
  RationalTriangleTransfer BinaryTarget ExtremeHull HullVertices HullDimension
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- A nonzero positive scaling of an ordinary convex-hull point. -/
def PositiveHull (S : Point3 K → Prop) (p : Point3 K) : Prop :=
  ∃ q : Point3 K, ∃ t : K, Hull S q ∧ 0<t ∧ p=fieldScale t q

theorem positiveHull_point (S : Point3 K → Prop) (p : Point3 K) (hp : S p) :
    PositiveHull S p := by
  refine ⟨p,1,Hull.point hp,by grind,?_⟩
  apply point_ext <;> unfold fieldScale <;> grind

theorem positiveHull_mix (S : Point3 K → Prop) (p q : Point3 K) (a b : K)
    (hp : PositiveHull S p) (hq : PositiveHull S q) (ha : 0<a) (hb : 0<b) :
    PositiveHull S (mix a b p q) := by
  obtain ⟨x,s,hx,hs,rfl⟩ := hp
  obtain ⟨y,t,hy,ht,rfl⟩ := hq
  have has : 0<a*s := OrderedRing.mul_pos ha hs
  have hbt : 0<b*t := OrderedRing.mul_pos hb ht
  have hT : 0<a*s+b*t := by grind
  have hT0 : a*s+b*t≠0 := by grind
  have hu := TriangleSemantics.positive_division has hT
  have hv := TriangleSemantics.positive_division hbt hT
  have huv : (a*s)/(a*s+b*t)+(b*t)/(a*s+b*t)=1 := by grind
  refine ⟨mix ((a*s)/(a*s+b*t)) ((b*t)/(a*s+b*t)) x y,a*s+b*t,
    Hull.combine (Preorder.le_of_lt hu) (Preorder.le_of_lt hv) huv hx hy,hT,?_⟩
  apply point_ext <;> unfold mix fieldScale <;> grind

theorem positiveHull_zero (S : Point3 K → Prop) :
    PositiveHull S fieldZero → Hull S fieldZero := by
  rintro ⟨q,t,hq,ht,he⟩
  have ht0 : t≠0 := by grind
  have hx := congrArg Point3.x he
  have hy := congrArg Point3.y he
  have hz := congrArg Point3.z he
  have hq0 : q=fieldZero := by
    apply point_ext <;> unfold fieldZero fieldScale at * <;> grind
  simpa only [hq0] using hq

theorem dot_mix_left (a b : K) (p q r : Point3 K) :
    dot (mix a b p q) r=a*dot p r+b*dot q r := by
  unfold dot mix
  grind

noncomputable def eliminate (axis : Point3 K) (xs : List (Point3 K)) : List (Point3 K) := by
  classical
  exact (xs.filter (fun p => decide (dot axis p=0))) ++
    ((xs.filter (fun p => decide (0<dot axis p))).flatMap fun p =>
      (xs.filter (fun q => decide (dot axis q<0))).map fun q =>
        mix (-(dot axis q)) (dot axis p) p q)

theorem mem_eliminate (axis : Point3 K) (xs : List (Point3 K)) (r : Point3 K) :
    r∈eliminate axis xs ↔
      (r∈xs ∧ dot axis r=0) ∨
      ∃p, p∈xs ∧ 0<dot axis p ∧ ∃q, q∈xs ∧ dot axis q<0 ∧
        r=mix (-(dot axis q)) (dot axis p) p q := by
  classical
  simp only [eliminate,List.mem_append,List.mem_filter,List.mem_flatMap,List.mem_map,
    decide_eq_true_eq]
  constructor
  · rintro (h | ⟨p,⟨hp,hpos⟩,q,⟨hq,hneg⟩,he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p,hp,hpos,q,hq,hneg,he.symm⟩
  · rintro (h | ⟨p,hp,hpos,q,hq,hneg,he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p,⟨hp,hpos⟩,q,⟨hq,hneg⟩,he.symm⟩

theorem eliminate_positiveHull (S : Point3 K → Prop) (axis : Point3 K)
    (xs : List (Point3 K)) (h : ∀p, p∈xs → PositiveHull S p) :
    ∀p, p∈eliminate axis xs → PositiveHull S p := by
  intro r hr
  rcases (mem_eliminate axis xs r).mp hr with ⟨hr,_⟩ | ⟨p,hp,hpos,q,hq,hneg,rfl⟩
  · exact h r hr
  · exact positiveHull_mix S p q _ _ (h p hp) (h q hq) (by grind) hpos

theorem eliminate_axis_zero (axis : Point3 K) (xs : List (Point3 K)) :
    ∀p, p∈eliminate axis xs → dot axis p=0 := by
  intro r hr
  rcases (mem_eliminate axis xs r).mp hr with ⟨_,hz⟩ | ⟨p,_,_,q,_,_,rfl⟩
  · exact hz
  · rw [dot_mix]
    grind

theorem eliminate_preserves_zero (axis other : Point3 K) (xs : List (Point3 K))
    (h : ∀p, p∈xs → dot other p=0) :
    ∀p, p∈eliminate axis xs → dot other p=0 := by
  intro r hr
  rcases (mem_eliminate axis xs r).mp hr with ⟨hr,_⟩ | ⟨p,hp,_,q,hq,_,rfl⟩
  · exact h r hr
  · rw [dot_mix,h p hp,h q hq]
    grind

/-- One coordinate is reconstructed using the proved finite strict affine
feasibility theorem. The eliminated list is the actual finite row list. -/
theorem eliminate_lift (axis : Point3 K) (xs : List (Point3 K)) (n : Point3 K)
    (h : ∀p, p∈eliminate axis xs → 0<dot n p) :
    ∃N : Point3 K, ∀p, p∈xs → 0<dot N p := by
  classical
  let rows : List (LinearFeasibility.One K) := xs.map fun p => ⟨dot axis p,dot n p⟩
  have hc : LinearFeasibility.Compatible rows := by
    constructor
    · intro row hr hz
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
      exact h p ((mem_eliminate axis xs p).mpr (Or.inl ⟨hp,hz⟩))
    · intro rp hrp rq hrq hpos hneg
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hrp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hrq
      have hh := h (mix (-(dot axis q)) (dot axis p) p q)
        ((mem_eliminate axis xs _).mpr (Or.inr ⟨p,hp,hpos,q,hq,hneg,rfl⟩))
      rw [dot_mix] at hh
      change 0<dot axis p*dot n q-dot axis q*dot n p
      grind
  obtain ⟨t,ht⟩ := LinearFeasibility.compatible_implies_feasible rows hc
  refine ⟨mix 1 t n axis,?_⟩
  intro p hp
  have hh := ht ⟨dot axis p,dot n p⟩ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  rw [dot_mix_left]
  unfold LinearFeasibility.eval1 at hh
  grind

def axisX : Point3 K := ⟨1,0,0⟩
def axisY : Point3 K := ⟨0,1,0⟩
def axisZ : Point3 K := ⟨0,0,1⟩

theorem three_axes_zero (p : Point3 K)
    (hx : dot axisX p=0) (hy : dot axisY p=0) (hz : dot axisZ p=0) :
    p=fieldZero := by
  apply point_ext <;> unfold axisX axisY axisZ dot fieldZero at * <;> grind

/-- Strict separation of the origin from any finite convex hull over an
ordered field, proved by three explicit coordinate eliminations. -/
theorem finite_strict_separation (xs : List (Point3 K))
    (h0 : ¬Hull (fun p => p∈xs) fieldZero) :
    ∃n : Point3 K, ∀p, p∈xs → 0<dot n p := by
  let ys := eliminate (axisX (K:=K)) xs
  let zs := eliminate (axisY (K:=K)) ys
  let ws := eliminate (axisZ (K:=K)) zs
  have hxs : ∀p, p∈xs → PositiveHull (fun q => q∈xs) p :=
    fun p hp => positiveHull_point _ p hp
  have hys := eliminate_positiveHull _ axisX xs hxs
  have hzs := eliminate_positiveHull _ axisY ys hys
  have hws := eliminate_positiveHull _ axisZ zs hzs
  have hyx := eliminate_axis_zero (axisX (K:=K)) xs
  have hzx := eliminate_preserves_zero (axisY (K:=K)) axisX ys hyx
  have hzy := eliminate_axis_zero (axisY (K:=K)) ys
  have hwx := eliminate_preserves_zero (axisZ (K:=K)) axisX zs hzx
  have hwy := eliminate_preserves_zero (axisZ (K:=K)) axisY zs hzy
  have hwz := eliminate_axis_zero (axisZ (K:=K)) zs
  have hempty : ∀p, p∈ws → False := by
    intro p hp
    have he := three_axes_zero p (hwx p hp) (hwy p hp) (hwz p hp)
    exact h0 (positiveHull_zero _ (he ▸ hws p hp))
  have hstart : ∀p, p∈ws → 0<dot (fieldZero (K:=K)) p :=
    fun p hp => False.elim (hempty p hp)
  obtain ⟨nz,hnz⟩ := eliminate_lift axisZ zs fieldZero hstart
  obtain ⟨ny,hny⟩ := eliminate_lift axisY ys nz hnz
  exact eliminate_lift axisX xs ny hny

end ConvexUnfolding.FiniteSeparation
