module

public import ConvexUnfolding.Input.SupportingFaces

/-!
# Noncollinear generators of a supporting face

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The hull is the independent convex-combination hull from SupportingFaces.
Noncollinearity of three points in an exposed face is proved to force three
noncollinear original generators on the same supporting plane. No facet
completeness certificate is accepted as data.
-/

@[expose] public section

namespace ConvexUnfolding.FiniteHullGenerators

open SupportingFaces
open Lean.Grind Std

variable {K : Type u} [Field K]

/-- Vanishing of the three coordinates of the ordinary affine cross product. -/
def Collinear (a b c : Point3 K) : Prop :=
  (b.y-a.y)*(c.z-a.z)-(b.z-a.z)*(c.y-a.y)=0 ∧
  (b.z-a.z)*(c.x-a.x)-(b.x-a.x)*(c.z-a.z)=0 ∧
  (b.x-a.x)*(c.y-a.y)-(b.y-a.y)*(c.x-a.x)=0

theorem collinear_mix_first (a b c d : Point3 K) (u v : K)
    (huv : u+v=1) (ha : Collinear a c d) (hb : Collinear b c d) :
    Collinear (mix u v a b) c d := by
  unfold Collinear mix at *
  rcases ha with ⟨ha1,ha2,ha3⟩
  rcases hb with ⟨hb1,hb2,hb3⟩
  constructor
  · grind
  constructor <;> grind

theorem collinear_mix_second (a b c d : Point3 K) (u v : K)
    (huv : u+v=1) (hb : Collinear a b d) (hc : Collinear a c d) :
    Collinear a (mix u v b c) d := by
  unfold Collinear mix at *
  rcases hb with ⟨hb1,hb2,hb3⟩
  rcases hc with ⟨hc1,hc2,hc3⟩
  constructor
  · grind
  constructor <;> grind

theorem collinear_mix_third (a b c d : Point3 K) (u v : K)
    (huv : u+v=1) (hc : Collinear a b c) (hd : Collinear a b d) :
    Collinear a b (mix u v c d) := by
  unfold Collinear mix at *
  rcases hc with ⟨hc1,hc2,hc3⟩
  rcases hd with ⟨hd1,hd2,hd3⟩
  constructor
  · grind
  constructor <;> grind

variable [LE K]

theorem collinear_hull_first (S : Point3 K → Prop) (b c : Point3 K)
    (h : ∀a, S a → Collinear a b c) :
    ∀a, Hull S a → Collinear a b c := by
  intro a ha
  induction ha with
  | point hp => exact h _ hp
  | @combine p q u v hu hv huv hp hq ihp ihq =>
      exact collinear_mix_first p q b c u v huv ihp ihq

theorem collinear_hull_second (S : Point3 K → Prop) (a c : Point3 K)
    (h : ∀b, S b → Collinear a b c) :
    ∀b, Hull S b → Collinear a b c := by
  intro b hb
  induction hb with
  | point hp => exact h _ hp
  | @combine p q u v hu hv huv hp hq ihp ihq =>
      exact collinear_mix_second a p q c u v huv ihp ihq

theorem collinear_hull_third (S : Point3 K → Prop) (a b : Point3 K)
    (h : ∀c, S c → Collinear a b c) :
    ∀c, Hull S c → Collinear a b c := by
  intro c hc
  induction hc with
  | point hp => exact h _ hp
  | @combine p q u v hu hv huv hp hq ihp ihq =>
      exact collinear_mix_third a b p q u v huv ihp ihq

theorem collinear_generators_hull (S : Point3 K → Prop)
    (h : ∀a, S a → ∀b, S b → ∀c, S c → Collinear a b c)
    (p q r : Point3 K) (hp : Hull S p) (hq : Hull S q) (hr : Hull S r) :
    Collinear p q r := by
  apply collinear_hull_first S q r ?_ p hp
  intro a ha
  apply collinear_hull_second S a r ?_ q hq
  intro b hb
  exact collinear_hull_third S a b (h a ha b hb) r hr

/-- An actual affine dimension witness in the hull forces one among the
original generators. This is valid even without finiteness of the generator
set; the inductive hull has finite convex-combination witnesses. -/
theorem noncollinear_generators (S : Point3 K → Prop)
    (p q r : Point3 K) (hp : Hull S p) (hq : Hull S q) (hr : Hull S r)
    (hn : ¬ Collinear p q r) :
    ∃a b c, S a ∧ S b ∧ S c ∧ ¬ Collinear a b c := by
  classical
  apply Classical.byContradiction
  intro h
  apply hn
  apply collinear_generators_hull S ?_ p q r hp hq hr
  intro a ha b hb c hc
  apply Classical.byContradiction
  intro habc
  exact h ⟨a,b,c,ha,hb,hc,habc⟩

variable [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The generator triple belongs to the exposed face itself, not just to the
ambient hull. The plane restriction follows from convexity and support. -/
theorem exposed_noncollinear_generators (S : Point3 K → Prop)
    (n : Point3 K) (d : K) (hs : ∀p, S p → dot n p≤d)
    (p q r : Point3 K) (hp : Exposed S n d p)
    (hq : Exposed S n d q) (hr : Exposed S n d r)
    (hn : ¬ Collinear p q r) :
    ∃a b c, S a ∧ S b ∧ S c ∧ dot n a=d ∧ dot n b=d ∧ dot n c=d ∧
      ¬ Collinear a b c := by
  have hp' := hull_on_support S n d hs p hp.1 hp.2
  have hq' := hull_on_support S n d hs q hq.1 hq.2
  have hr' := hull_on_support S n d hs r hr.1 hr.2
  obtain ⟨a,b,c,ha,hb,hc,habc⟩ :=
    noncollinear_generators (fun s => S s ∧ dot n s=d) p q r hp' hq' hr' hn
  exact ⟨a,b,c,ha.1,hb.1,hc.1,ha.2,hb.2,hc.2,habc⟩

open RationalTriangleTransfer in
theorem collinear_lift (a b c : Point3 Rat) :
    Collinear (lift3 (K:=K) a) (lift3 b) (lift3 c) ↔ Collinear a b c := by
  simp only [Collinear,lift3,← embed_sub,← embed_mul,embed_eq_zero]

/-- The supporting-plane dimension witness yields three actual members of
the supplied rational vertex list, even if the plane and witness points
themselves have nonrational coordinates in the ordered field. -/
theorem rational_exposed_generators (vs : List (Point3 Rat))
    (n : Point3 K) (d : K)
    (hs : ∀v, v∈vs → dot n (lift3 v)≤d)
    (p q r : Point3 K) (hp : Exposed (LiftedVertices vs) n d p)
    (hq : Exposed (LiftedVertices vs) n d q)
    (hr : Exposed (LiftedVertices vs) n d r)
    (hn : ¬ Collinear p q r) :
    ∃a b c : Point3 Rat, a∈vs ∧ b∈vs ∧ c∈vs ∧
      dot n (lift3 a)=d ∧ dot n (lift3 b)=d ∧ dot n (lift3 c)=d ∧
      ¬ Collinear a b c := by
  have hs' : ∀v, LiftedVertices vs v → dot n v≤d := by
    intro v hv
    obtain ⟨w,hw,hvw⟩ := hv
    rw [hvw]
    exact hs w hw
  obtain ⟨a,b,c,ha,hb,hc,ha',hb',hc',hn'⟩ :=
    exposed_noncollinear_generators (LiftedVertices vs) n d hs' p q r hp hq hr hn
  obtain ⟨a0,ha0,rfl⟩ := ha
  obtain ⟨b0,hb0,rfl⟩ := hb
  obtain ⟨c0,hc0,rfl⟩ := hc
  exact ⟨a0,b0,c0,ha0,hb0,hc0,ha',hb',hc',fun h => hn' ((collinear_lift a0 b0 c0).mpr h)⟩

end ConvexUnfolding.FiniteHullGenerators
