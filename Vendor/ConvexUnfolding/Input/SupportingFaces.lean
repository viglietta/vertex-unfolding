module

public import ConvexUnfolding.Development.RationalTriangleTransfer

/-!
# Strict supporting-plane certificates and exposed triangular faces

Copyright (c) 2026 Robert D. Barish. Apache-2.0.

The hull below is the smallest set containing the supplied points and closed
under convex combinations. It is defined independently of supporting-plane
tests. Strict support certificates are proved to describe its exposed faces.
The argument works over any genuine ordered field; no geometric oracle or
new axiom is introduced. A topological Euclidean-space adapter is separate.
-/

@[expose] public section

namespace ConvexUnfolding.SupportingFaces

open Lean.Grind Std

structure Point3 (K : Type u) where
  x : K
  y : K
  z : K
deriving DecidableEq

variable {K : Type u} [Field K]

def mix (a b : K) (p q : Point3 K) : Point3 K :=
  ⟨a*p.x+b*q.x, a*p.y+b*q.y, a*p.z+b*q.z⟩

def dot (p q : Point3 K) : K := p.x*q.x+p.y*q.y+p.z*q.z

omit [Field K] in
theorem point_ext (p q : Point3 K) (hx : p.x=q.x) (hy : p.y=q.y)
    (hz : p.z=q.z) : p=q := by
  cases p
  cases q
  simp_all

theorem dot_mix (n p q : Point3 K) (a b : K) :
    dot n (mix a b p q)=a*dot n p+b*dot n q := by
  unfold dot mix
  grind

theorem mix_zero_left (p q : Point3 K) : mix (0:K) 1 p q=q := by
  apply point_ext <;> unfold mix <;> grind

theorem mix_zero_right (p q : Point3 K) : mix (1:K) 0 p q=p := by
  apply point_ext <;> unfold mix <;> grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The algebraic convex hull: points obtained by finitely many nonnegative
affine combinations of the original points. -/
inductive Hull (S : Point3 K → Prop) : Point3 K → Prop where
  | point {p} : S p → Hull S p
  | combine {p q} {a b : K} :
      0≤a → 0≤b → a+b=1 → Hull S p → Hull S q → Hull S (mix a b p q)

/-- A set closed under two-point convex combinations. -/
def IsConvex (S : Point3 K → Prop) : Prop :=
  ∀ p q a b, S p → S q → 0≤a → 0≤b → a+b=1 → S (mix a b p q)

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem hull_convex (S : Point3 K → Prop) : IsConvex (Hull S) := by
  intro p q a b hp hq ha hb hs
  exact Hull.combine ha hb hs hp hq

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- The independently defined hull has the defining least-convex-set property. -/
theorem hull_minimal (S T : Point3 K → Prop) (hST : ∀p, S p → T p)
    (hT : IsConvex T) : ∀p, Hull S p → T p := by
  intro p hp
  induction hp with
  | point h => exact hST _ h
  | combine ha hb hs hp hq ihp ihq => exact hT _ _ _ _ ihp ihq ha hb hs

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem hull_mono (S T : Point3 K → Prop) (hST : ∀p, S p → T p) :
    ∀p, Hull S p → Hull T p := by
  exact hull_minimal S (Hull T) (fun p hp => Hull.point (hST p hp)) (hull_convex T)

/-- Every supporting half-space of the vertices supports their entire hull. -/
theorem hull_in_halfspace (S : Point3 K → Prop) (n : Point3 K) (c : K)
    (hS : ∀p, S p → dot n p≤c) : ∀p, Hull S p → dot n p≤c := by
  intro p hp
  induction hp with
  | point h => exact hS _ h
  | @combine p q a b ha hb hs hp hq ihp ihq =>
      rw [dot_mix]
      have h1 := OrderedRing.mul_nonneg ha (show 0≤c-dot n p from by grind)
      have h2 := OrderedRing.mul_nonneg hb (show 0≤c-dot n q from by grind)
      have hid : c-(a*dot n p+b*dot n q) = a*(c-dot n p)+b*(c-dot n q) := by grind
      grind

/-- An equality in a nonnegative weighted average at its common upper bound
forces every positive-weight entry to attain that upper bound. -/
theorem average_at_upper_bound (a b x y c : K) (ha : 0<a) (hb : 0≤b)
    (hs : a+b=1) (hx : x≤c) (hy : y≤c) (he : a*x+b*y=c) : x=c := by
  have hgap : 0≤c-y := by grind
  have hnonneg := OrderedRing.mul_nonneg hb hgap
  have hxa : 0≤c-x := by grind
  have hsum : a*(c-x)+b*(c-y)=0 := by grind
  by_cases hzero : c-x=0
  · grind
  · have hpos : 0<c-x := by grind
    have hprod := OrderedRing.mul_pos ha hpos
    grind

/-- A convex-hull point on a supporting plane is a convex combination of
original vertices on that plane. This is not a definition of a face. -/
theorem hull_on_support (S : Point3 K → Prop) (n : Point3 K) (c : K)
    (hS : ∀p, S p → dot n p≤c) :
    ∀p, Hull S p → dot n p=c → Hull (fun q => S q ∧ dot n q=c) p := by
  intro p hp
  induction hp with
  | point h => intro he; exact Hull.point ⟨h,he⟩
  | @combine p q a b ha hb hs hp hq ihp ihq =>
      intro he
      have hx := hull_in_halfspace S n c hS p hp
      have hy := hull_in_halfspace S n c hS q hq
      have havg : a*dot n p+b*dot n q=c := by
        rw [← dot_mix]
        exact he
      by_cases haz : a=0
      · have hb1 : b=1 := by grind
        have heq : dot n q=c := by grind
        simpa [haz,hb1,mix_zero_left] using ihq heq
      · have hap : 0<a := by grind
        have hpx := average_at_upper_bound a b _ _ c hap hb hs hx hy havg
        by_cases hbz : b=0
        · have ha1 : a=1 := by grind
          simpa [hbz,ha1,mix_zero_right] using ihp hpx
        · have hbp : 0<b := by grind
          have hqy : dot n q=c :=
            average_at_upper_bound b a _ _ c hbp ha (by grind) hy hx (by grind)
          exact Hull.combine ha hb hs (ihp hpx) (ihq hqy)

/-- Three designated corners, independently of their supporting plane. -/
def Corners (a b c : Point3 K) (p : Point3 K) : Prop := p=a ∨ p=b ∨ p=c

instance [DecidableEq K] (a b c p : Point3 K) : Decidable (Corners a b c p) :=
  inferInstanceAs (Decidable (p=a ∨ p=b ∨ p=c))

/-- A strict vertex-level supporting certificate for the three corners. -/
structure StrictTriangleSupport (S : Point3 K → Prop) (a b c n : Point3 K)
    (d : K) : Prop where
  corner_a : S a
  corner_b : S b
  corner_c : S c
  plane_a : dot n a=d
  plane_b : dot n b=d
  plane_c : dot n c=d
  strict_other : ∀p, S p → ¬ Corners a b c p → dot n p<d

/-- The exposed face cut out of the independently constructed convex hull. -/
def Exposed (S : Point3 K → Prop) (n : Point3 K) (d : K) (p : Point3 K) : Prop :=
  Hull S p ∧ dot n p=d

omit [OrderedRing K] in
theorem strictTriangleSupport_vertex_halfspace (S : Point3 K → Prop)
    (a b c n : Point3 K) (d : K) (h : StrictTriangleSupport S a b c n d) :
    ∀p, S p → dot n p≤d := by
  intro p hp
  by_cases hc : Corners a b c p
  · rcases hc with rfl | rfl | rfl
    · rw [h.plane_a]; exact Std.le_refl _
    · rw [h.plane_b]; exact Std.le_refl _
    · rw [h.plane_c]; exact Std.le_refl _
  · exact Preorder.le_of_lt (h.strict_other p hp hc)

/-- Strict supporting-plane checks prove that the exposed face is exactly
the triangle's convex hull. They exclude every other original vertex. -/
theorem exposed_iff_triangle_hull (S : Point3 K → Prop) (a b c n : Point3 K)
    (d : K) (h : StrictTriangleSupport S a b c n d) (p : Point3 K) :
    Exposed S n d p ↔ Hull (Corners a b c) p := by
  have hhalf := strictTriangleSupport_vertex_halfspace S a b c n d h
  constructor
  · intro ⟨hp,he⟩
    have hon := hull_on_support S n d hhalf p hp he
    apply hull_mono _ _ ?_ p hon
    intro q ⟨hq,heq⟩
    by_cases hc : Corners a b c q
    · exact hc
    · have hlt := h.strict_other q hq hc
      grind
  · intro hp
    constructor
    · apply hull_mono _ _ ?_ p hp
      intro q hq
      rcases hq with rfl | rfl | rfl
      · exact h.corner_a
      · exact h.corner_b
      · exact h.corner_c
    · induction hp with
      | point hq =>
          rcases hq with rfl | rfl | rfl
          · exact h.plane_a
          · exact h.plane_b
          · exact h.plane_c
      | combine ha hb hs hp hq ihp ihq => rw [dot_mix,ihp,ihq]; grind

/-- The ordinary three-corner affine combination in three-space. -/
def triangleCombination (a b c : Point3 K) (α β γ : K) : Point3 K :=
  ⟨α*a.x+β*b.x+γ*c.x, α*a.y+β*b.y+γ*c.y, α*a.z+β*b.z+γ*c.z⟩

/-- The closed geometric triangle, via its three nonnegative barycentric
coordinates rather than supporting-plane equations. -/
def InTriangle (a b c p : Point3 K) : Prop :=
  ∃α β γ : K, 0≤α ∧ 0≤β ∧ 0≤γ ∧ α+β+γ=1 ∧
    p=triangleCombination a b c α β γ

/-- The hull of the three corners has exactly the usual triangle semantics. -/
theorem triangle_hull_iff_barycentric (a b c p : Point3 K) :
    Hull (Corners a b c) p ↔ InTriangle a b c p := by
  constructor
  · intro hp
    induction hp with
    | point hc =>
        rcases hc with rfl | rfl | rfl
        · refine ⟨1,0,0,by grind,by grind,by grind,by grind,?_⟩
          apply point_ext <;> unfold triangleCombination <;> grind
        · refine ⟨0,1,0,by grind,by grind,by grind,by grind,?_⟩
          apply point_ext <;> unfold triangleCombination <;> grind
        · refine ⟨0,0,1,by grind,by grind,by grind,by grind,?_⟩
          apply point_ext <;> unfold triangleCombination <;> grind
    | @combine p q u v hu hv huv hp hq ihp ihq =>
        obtain ⟨α,β,γ,hα,hβ,hγ,hs,rfl⟩ := ihp
        obtain ⟨α',β',γ',hα',hβ',hγ',hs',rfl⟩ := ihq
        have h1 := OrderedRing.mul_nonneg hu hα
        have h2 := OrderedRing.mul_nonneg hv hα'
        have h3 := OrderedRing.mul_nonneg hu hβ
        have h4 := OrderedRing.mul_nonneg hv hβ'
        have h5 := OrderedRing.mul_nonneg hu hγ
        have h6 := OrderedRing.mul_nonneg hv hγ'
        refine ⟨u*α+v*α',u*β+v*β',u*γ+v*γ',by grind,by grind,by grind,by grind,?_⟩
        apply point_ext <;> unfold triangleCombination mix <;> grind
  · intro ⟨α,β,γ,hα,hβ,hγ,hs,he⟩
    have ha : Hull (Corners a b c) a := Hull.point (Or.inl rfl)
    have hb : Hull (Corners a b c) b := Hull.point (Or.inr (Or.inl rfl))
    have hc : Hull (Corners a b c) c := Hull.point (Or.inr (Or.inr rfl))
    by_cases hz : α+β=0
    · have haz : α=0 := by grind
      have hbz : β=0 := by grind
      have hγ1 : γ=1 := by grind
      have hpc : p=c := by
        rw [he]
        apply point_ext <;> unfold triangleCombination <;> grind
      exact hpc ▸ hc
    · have hab : 0<α+β := by grind
      have hinv : 0≤(α+β)⁻¹ :=
        Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hab)
      have hαdiv : 0≤α/(α+β) := by
        rw [Field.div_eq_mul_inv]
        exact OrderedRing.mul_nonneg hα hinv
      have hβdiv : 0≤β/(α+β) := by
        rw [Field.div_eq_mul_inv]
        exact OrderedRing.mul_nonneg hβ hinv
      have hdivsum : α/(α+β)+β/(α+β)=1 := by grind
      have habh := Hull.combine hαdiv hβdiv hdivsum ha hb
      have hresult := Hull.combine (show 0≤α+β from by grind) hγ hs habh hc
      have hp : p=mix (α+β) γ (mix (α/(α+β)) (β/(α+β)) a b) c := by
        rw [he]
        apply point_ext <;> unfold triangleCombination mix <;> grind
      exact hp ▸ hresult

/-- The checked exposed face is the actual nonnegative-barycentric triangle,
including its boundary. This theorem does not define faces by the checker. -/
theorem exposed_iff_triangle (S : Point3 K → Prop) (a b c n : Point3 K)
    (d : K) (h : StrictTriangleSupport S a b c n d) (p : Point3 K) :
    Exposed S n d p ↔ InTriangle a b c p := by
  exact (exposed_iff_triangle_hull S a b c n d h p).trans
    (triangle_hull_iff_barycentric a b c p)

/-- Executable rational support checks, scanning the supplied vertex list.
The test does not use the convex-hull predicate as an oracle. -/
def checkRationalSupport (vs : List (Point3 Rat)) (a b c n : Point3 Rat)
    (d : Rat) : Bool :=
  decide (a∈vs) && decide (b∈vs) && decide (c∈vs) &&
  decide (dot n a=d) && decide (dot n b=d) && decide (dot n c=d) &&
  vs.all (fun p => decide (Corners a b c p ∨ dot n p<d))

/-- Executable finite support checks have exactly the stated strict
supporting-plane semantics over the actual rational field. -/
theorem checkRationalSupport_correct (vs : List (Point3 Rat)) (a b c n : Point3 Rat)
    (d : Rat) : checkRationalSupport vs a b c n d=true ↔
      StrictTriangleSupport (fun p => p∈vs) a b c n d := by
  unfold checkRationalSupport
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · intro ⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hpa⟩,hpb⟩,hpc⟩,hall⟩
    refine ⟨ha,hb,hc,hpa,hpb,hpc,?_⟩
    intro p hp hn
    have hh := hall p hp
    grind
  · intro h
    refine ⟨⟨⟨⟨⟨⟨h.corner_a,h.corner_b⟩,h.corner_c⟩,h.plane_a⟩,h.plane_b⟩,h.plane_c⟩,?_⟩
    intro p hp
    by_cases hc : Corners a b c p
    · exact Or.inl hc
    · exact Or.inr (h.strict_other p hp hc)

/-- The exact rational checker proves a semantic exposed-triangle statement,
with the convex hull and the triangle both defined independently of it. -/
theorem checked_face_is_triangle (vs : List (Point3 Rat)) (a b c n : Point3 Rat)
    (d : Rat) (h : checkRationalSupport vs a b c n d=true) (p : Point3 Rat) :
    Exposed (fun q => q∈vs) n d p ↔ InTriangle a b c p := by
  exact exposed_iff_triangle (fun q => q∈vs) a b c n d
    ((checkRationalSupport_correct vs a b c n d).mp h) p

open RationalTriangleTransfer in
/-- Canonically interpret each rational spatial coordinate in an ordered field. -/
def lift3 (p : Point3 Rat) : Point3 K := ⟨embed p.x,embed p.y,embed p.z⟩

open RationalTriangleTransfer in
theorem dot_lift3 (p q : Point3 Rat) :
    dot (lift3 (K:=K) p) (lift3 q)=embed (dot p q) := by
  simp [dot,lift3,embed_add,embed_mul]

/-- The original finite vertex set interpreted by canonical field extension. -/
def LiftedVertices (vs : List (Point3 Rat)) (p : Point3 K) : Prop :=
  ∃q, q∈vs ∧ p=lift3 q

open RationalTriangleTransfer in
/-- All strict support obligations transfer to every ordered field. -/
theorem rational_support_over_field (vs : List (Point3 Rat)) (a b c n : Point3 Rat)
    (d : Rat) (h : checkRationalSupport vs a b c n d=true) :
    StrictTriangleSupport (LiftedVertices vs) (lift3 (K:=K) a) (lift3 b)
      (lift3 c) (lift3 n) (embed d) := by
  have hc := (checkRationalSupport_correct vs a b c n d).mp h
  refine ⟨⟨a,hc.corner_a,rfl⟩,⟨b,hc.corner_b,rfl⟩,⟨c,hc.corner_c,rfl⟩,
    ?_,?_,?_,?_⟩
  · rw [dot_lift3,hc.plane_a]
  · rw [dot_lift3,hc.plane_b]
  · rw [dot_lift3,hc.plane_c]
  · intro p ⟨q,hq,hpq⟩ hn
    subst p
    have hnot : ¬Corners a b c q := by
      intro hcorners
      apply hn
      rcases hcorners with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rw [dot_lift3]
    exact (embed_lt (K:=K) _ _).mpr (hc.strict_other q hq hnot)

open RationalTriangleTransfer in
/-- A finite rational support computation proves the complete exposed face
over any ordered field, including points with nonrational coordinates. -/
theorem checked_face_over_field (vs : List (Point3 Rat)) (a b c n : Point3 Rat)
    (d : Rat) (h : checkRationalSupport vs a b c n d=true) (p : Point3 K) :
    Exposed (LiftedVertices vs) (lift3 n) (embed d) p ↔
      InTriangle (lift3 a) (lift3 b) (lift3 c) p := by
  exact exposed_iff_triangle (LiftedVertices vs) (lift3 a) (lift3 b) (lift3 c)
    (lift3 n) (embed d) (rational_support_over_field vs a b c n d h) p

end ConvexUnfolding.SupportingFaces
