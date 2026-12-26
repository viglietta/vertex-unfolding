module

public import ConvexUnfolding.Development.RationalDevelopmentCertificate

/-!
# Uniqueness of a nonoverlapping development on a fixed retained tree

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The local argument uses positive barycentric interiors, rather than an assumed
hinge-side rule. Two nondegenerate triangles sharing an edge overlap when their
third corners lie on the same side. Thus interior disjointness selects exactly
one of the two metric hinge placements. Fixing the root then removes all choices
along a parent-before-child retained dual tree. No rational certificate encoding
is declared to be a counted object, and no complexity-class theorem is assumed.
-/

@[expose] public section

namespace ConvexUnfolding.CanonicalTreeUnfolding

open Lean.Grind Std TriangleSemantics RationalTriangleTransfer PlaneRigidity
  AffineNormalization RationalTreeDevelopment RationalDevelopmentCertificate

attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Swapping the shared edge's endpoints preserves the triangle's interior. -/
theorem interior_frontSwap (a b c p : Point K) :
    Interior (⟨b,a,c⟩ : Triangle K) p ↔ Interior ⟨a,b,c⟩ p := by
  constructor
  · intro ⟨α,β,γ,hα,hβ,hγ,hs,hp⟩
    refine ⟨β,α,γ,hβ,hα,hγ,?_,?_⟩
    · grind
    · rw [hp]
      apply Prod.ext <;> unfold combination <;> grind
  · intro ⟨α,β,γ,hα,hβ,hγ,hs,hp⟩
    refine ⟨β,α,γ,hβ,hα,hγ,?_,?_⟩
    · grind
    · rw [hp]
      apply Prod.ext <;> unfold combination <;> grind

/-- Cyclic corner relabelling preserves the positive barycentric interior. -/
theorem interior_cycle (a b c p : Point K) :
    Interior (⟨b,c,a⟩ : Triangle K) p ↔ Interior ⟨a,b,c⟩ p := by
  constructor
  · intro ⟨α,β,γ,hα,hβ,hγ,hs,hp⟩
    refine ⟨γ,α,β,hγ,hα,hβ,?_,?_⟩
    · grind
    · rw [hp]
      apply Prod.ext <;> unfold combination <;> grind
  · intro ⟨α,β,γ,hα,hβ,hγ,hs,hp⟩
    refine ⟨β,γ,α,hβ,hγ,hα,?_,?_⟩
    · grind
    · rw [hp]
      apply Prod.ext <;> unfold combination <;> grind

private theorem shared_combination_eq (a b c d : Point K) (x y z M : K)
    (hM : M≠0) (hs : z+x+y=1)
    (hc : c=combination (⟨a,b,d⟩ : Triangle K) z x y) :
    combination (⟨a,b,c⟩ : Triangle K) ((M-2)/(2*M)) (1/2) (1/M) =
      combination ⟨a,b,d⟩ ((M-2*x-2*y)/(2*M)) ((M+2*x)/(2*M)) (y/M) := by
  rw [hc]
  apply Prod.ext <;> simp only [combination] <;> grind

/-- Triangles with a shared edge and two strictly positive third-corner
orientations have an actual common positive-barycentric interior point. -/
theorem positive_shared_edge_overlap (a b c d : Point K)
    (hc : 0<orient a b c) (hd : 0<orient a b d) :
    ∃ p, Interior (⟨a,b,c⟩ : Triangle K) p ∧ Interior ⟨a,b,d⟩ p := by
  classical
  let x := orient d a c / orient a b d
  let y := orient a b c / orient a b d
  let z := orient b d c / orient a b d
  have hy : 0<y := positive_division hc hd
  have hden : orient a b d≠0 := by grind
  have hs : z+x+y=1 := barycentric_sum ⟨a,b,d⟩ c hden
  have hc' : c=combination (⟨a,b,d⟩ : Triangle K) z x y :=
    barycentric_reconstruction ⟨a,b,d⟩ c hden
  let m : K := if 0≤x then x else -x
  have hm : 0≤m ∧ x≤m ∧ -x≤m := by
    dsimp [m]
    split <;> grind
  let M := 4*(1+m+y)
  have hM : 0<M := by dsimp [M]; grind
  have hM0 : M≠0 := by grind
  have h2M : 0<2*M := by grind
  have hα : 0<(M-2)/(2*M) := positive_division (by dsimp [M]; grind) h2M
  have hβ : 0<(1:K)/2 := positive_division (by grind) (by grind)
  have hγ : 0<(1:K)/M := positive_division (by grind) hM
  have hα' : 0<(M-2*x-2*y)/(2*M) :=
    positive_division (by dsimp [M]; grind) h2M
  have hβ' : 0<(M+2*x)/(2*M) :=
    positive_division (by dsimp [M]; grind) h2M
  have hγ' : 0<y/M := positive_division hy hM
  refine ⟨combination ⟨a,b,c⟩ ((M-2)/(2*M)) (1/2) (1/M), ?_, ?_⟩
  · refine ⟨_,_,_,hα,hβ,hγ,?_,rfl⟩
    grind
  · refine ⟨(M-2*x-2*y)/(2*M), (M+2*x)/(2*M), y/M,
      hα',hβ',hγ',?_,?_⟩
    · grind
    · exact shared_combination_eq a b c d x y z M hM0 hs hc'

/-- The corresponding same-side overlap statement below the shared edge. -/
theorem negative_shared_edge_overlap (a b c d : Point K)
    (hc : orient a b c<0) (hd : orient a b d<0) :
    ∃ p, Interior (⟨a,b,c⟩ : Triangle K) p ∧ Interior ⟨a,b,d⟩ p := by
  have hc' : 0<orient b a c := by unfold orient at *; grind
  have hd' : 0<orient b a d := by unfold orient at *; grind
  obtain ⟨p,hp,hq⟩ := positive_shared_edge_overlap b a c d hc' hd'
  exact ⟨p,(interior_frontSwap a b c p).mp hp,(interior_frontSwap a b d p).mp hq⟩

/-- The tips are strictly on opposite sides of the specified hinge line. -/
def Opposite (a b c d : Point K) : Prop :=
  (0<orient a b c ∧ orient a b d<0) ∨
    (orient a b c<0 ∧ 0<orient a b d)

/-- Nondegenerate disjoint triangles sharing an edge necessarily choose
opposite sides. This is proved from their interiors, not postulated. -/
theorem disjoint_shared_edge_opposite (a b c d : Point K)
    (hc : orient a b c≠0) (hd : orient a b d≠0)
    (hdis : InteriorsDisjoint (⟨a,b,c⟩ : Triangle K) ⟨a,b,d⟩) :
    Opposite a b c d := by
  unfold Opposite
  by_cases hcp : 0<orient a b c
  · have hdn : orient a b d<0 := by
      by_cases hn : orient a b d<0
      · exact hn
      · have hdp : 0<orient a b d := by grind
        obtain ⟨p,hp,hq⟩ := positive_shared_edge_overlap a b c d hcp hdp
        exact False.elim (hdis p ⟨hp,hq⟩)
    exact Or.inl ⟨hcp,hdn⟩
  · have hcn : orient a b c<0 := by grind
    have hdp : 0<orient a b d := by
      by_cases hp : 0<orient a b d
      · exact hp
      · have hdn : orient a b d<0 := by grind
        obtain ⟨p,hp',hq⟩ := negative_shared_edge_overlap a b c d hcn hdn
        exact False.elim (hdis p ⟨hp',hq⟩)
    exact Or.inr ⟨hcn,hdp⟩

/-- Equal metric data and one prescribed strict hinge side determine a unique
vector. Only the elementary two-sign ambiguity is removed. -/
theorem same_side_metric_unique (u v w : Point K) (hu : sq u≠0)
    (hp : dot u v=dot u w) (ht : sq v=sq w)
    (hside : (0<det u v ∧ 0<det u w) ∨ (det u v<0 ∧ det u w<0)) : v=w := by
  have hv := lagrange u v
  have hw := lagrange u w
  have hsq : det u v*det u v=det u w*det u w := by grind
  have hd : det u v=det u w := by
    rcases square_two_signs (det u v) (det u w) hsq with h | h
    · exact h
    · rcases hside with hs | hs <;> grind
  rw [hinge_reconstruction u v hu,hinge_reconstruction u w hu,hp,hd]

/-- Once the parent triangle is fixed, a nonoverlapping child with specified
Gram data has a unique third corner on the retained shared edge. -/
theorem disjoint_hinge_unique (a b p c d : Point K)
    (hp : orient a b p≠0) (hc : orient a b c≠0) (hd : orient a b d≠0)
    (hmetric : dot (sub b a) (sub c a)=dot (sub b a) (sub d a) ∧
      sq (sub c a)=sq (sub d a))
    (hpc : InteriorsDisjoint (⟨a,b,p⟩ : Triangle K) ⟨a,b,c⟩)
    (hpd : InteriorsDisjoint (⟨a,b,p⟩ : Triangle K) ⟨a,b,d⟩) : c=d := by
  have hsc := disjoint_shared_edge_opposite a b p c hp hc hpc
  have hsd := disjoint_shared_edge_opposite a b p d hp hd hpd
  have hu : sq (sub b a)≠0 := by
    intro hz
    have he := (sq_zero_iff (sub b a)).mp hz
    have ha : b=a := by
      apply Prod.ext <;> unfold sub zero at he <;> grind
    exact hp (by rw [ha]; unfold orient; grind)
  have hside : (0<det (sub b a) (sub c a) ∧ 0<det (sub b a) (sub d a)) ∨
      (det (sub b a) (sub c a)<0 ∧ det (sub b a) (sub d a)<0) := by
    change (0<orient a b c ∧ 0<orient a b d) ∨
      (orient a b c<0 ∧ orient a b d<0)
    unfold Opposite at hsc hsd
    grind
  have he := same_side_metric_unique (sub b a) (sub c a) (sub d a)
    hu hmetric.1 hmetric.2 hside
  apply Prod.ext <;> unfold sub at he <;> grind

/-- A nonzero signed area entails a nonzero squared shared-edge length. -/
theorem hinge_length_nonzero (a b p : Point K) (hp : orient a b p≠0) :
    sq (sub b a)≠0 := by
  intro hz
  have he := (sq_zero_iff (sub b a)).mp hz
  have ha : b=a := by
    apply Prod.ext <;> unfold sub zero at he <;> grind
  exact hp (by rw [ha]; unfold orient; grind)

/-- Explicit deterministic placement on the side opposite the parent's tip.
The parameter `δ` is the positive doubled area of the child. -/
def oppositeTip [DecidableLT K] (a b p : Point K) (g δ : K) : Point K :=
  add a (hinge (sub b a) (g/sq (sub b a))
    ((if 0<orient a b p then -δ else δ)/sq (sub b a)))

/-- Any disjoint metric child equals the explicit opposite-side formula. -/
theorem oppositeTip_complete [DecidableLT K] (a b p c : Point K) (g t δ : K)
    (hp : orient a b p≠0) (hδ : 0<δ)
    (hg : dot (sub b a) (sub c a)=g) (ht : sq (sub c a)=t)
    (harea : δ*δ=sq (sub b a)*t-g*g)
    (hdis : InteriorsDisjoint (⟨a,b,p⟩ : Triangle K) ⟨a,b,c⟩) :
    c=oppositeTip a b p g δ := by
  have hu := hinge_length_nonzero a b p hp
  have hl := lagrange (sub b a) (sub c a)
  have ha : det (sub b a) (sub c a)*det (sub b a) (sub c a)=δ*δ := by grind
  have hc : orient a b c≠0 := by
    change det (sub b a) (sub c a)≠0
    intro hz
    have hh : δ*δ=0 := by grind
    rcases Field.of_mul_eq_zero hh with h | h <;> grind
  have ho := disjoint_shared_edge_opposite a b p c hp hc hdis
  have he : det (sub b a) (sub c a)=(if 0<orient a b p then -δ else δ) := by
    have hh := square_two_signs (det (sub b a) (sub c a)) δ ha
    change orient a b c=(if 0<orient a b p then -δ else δ)
    change orient a b c=δ ∨ orient a b c= -δ at hh
    unfold Opposite at ho
    split <;> grind
  have hv := hinge_reconstruction (sub b a) (sub c a) hu
  rw [hg,he] at hv
  unfold oppositeTip
  rw [← hv]
  apply Prod.ext <;> unfold add sub <;> grind

/-- The remaining corner index, determined solely by the two edge labels.
Only calls with distinct edge labels are used by the correctness theorems. -/
def remaining (i j : Fin 3) : Fin 3 :=
  if i≠0 ∧ j≠0 then 0 else if i≠1 ∧ j≠1 then 1 else 2

/-- View any specified parent edge as the first two corners. -/
def hingeView (q : Triangle K) (i j : Fin 3) : Triangle K :=
  ⟨corner q i,corner q j,corner q (remaining i j)⟩

private theorem corner_index_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have hi := i.isLt
  have hv : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases hv with h | h | h
  · left; exact Fin.ext h
  · right; left; exact Fin.ext h
  · right; right; exact Fin.ext h

/-- A genuine edge view preserves the full barycentric interior. -/
theorem hingeView_interior (q : Triangle K) (i j : Fin 3) (hij : i≠j) (p : Point K) :
    Interior (hingeView q i j) p ↔ Interior q p := by
  rcases corner_index_cases i with rfl | rfl | rfl <;>
    rcases corner_index_cases j with rfl | rfl | rfl
  all_goals try exact False.elim (hij rfl)
  · simp [hingeView,remaining,corner]
  · simpa [hingeView,remaining,corner,swap] using interior_swap q p
  · simpa [hingeView,remaining,corner] using interior_frontSwap q.a q.b q.c p
  · simpa [hingeView,remaining,corner] using interior_cycle q.a q.b q.c p
  · have h := (interior_cycle q.b q.c q.a p).trans (interior_cycle q.a q.b q.c p)
    simpa [hingeView,remaining,corner] using h
  · have h := (interior_frontSwap q.b q.c q.a p).trans (interior_cycle q.a q.b q.c p)
    simpa [hingeView,remaining,corner] using h

/-- A genuine edge view of a nondegenerate parent is nondegenerate. -/
theorem hingeView_nondegenerate (q : Triangle K) (i j : Fin 3) (hij : i≠j)
    (hq : Nondegenerate q) : Nondegenerate (hingeView q i j) := by
  rcases corner_index_cases i with rfl | rfl | rfl <;>
    rcases corner_index_cases j with rfl | rfl | rfl
  all_goals try exact False.elim (hij rfl)
  all_goals simp [hingeView,remaining,corner,Nondegenerate,orient] at *
  all_goals grind

/-- Relabelling just the parent by a genuine edge view preserves disjointness. -/
theorem hingeView_disjoint (q r : Triangle K) (i j : Fin 3) (hij : i≠j)
    (hdis : InteriorsDisjoint q r) : InteriorsDisjoint (hingeView q i j) r := by
  intro p ⟨hq,hr⟩
  exact hdis p ⟨(hingeView_interior q i j hij p).mp hq,hr⟩

/-- A retained dual tree with its labeled parent edges has at most one
nondegenerate, nonoverlapping development after its root is fixed. -/
theorem rooted_tree_unique (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (q r : Nat → Triangle K) (data : Nat → MetricData)
    (hroot : q 0=r 0)
    (hqtree : TreeGlued F parent left right q) (hrtree : TreeGlued F parent left right r)
    (hedge : ∀i, 0<i → i<F → left i≠right i)
    (hqmetric : ∀i, i<F → Realizes (q i) (data i))
    (hrmetric : ∀i, i<F → Realizes (r i) (data i))
    (hqnondeg : ∀i, i<F → Nondegenerate (q i))
    (hrnondeg : ∀i, i<F → Nondegenerate (r i))
    (hqdis : PairwiseDisjoint F q) (hrdis : PairwiseDisjoint F r) :
    ∀i, i<F → q i=r i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hz : i=0
    · subst i; exact hroot
    · have hip : 0<i := by omega
      obtain ⟨hp,ha,hb⟩ := hqtree i hip hi
      obtain ⟨_,ha',hb'⟩ := hrtree i hip hi
      have hpar := ih (parent i) hp (by omega)
      have hae : (q i).a=(r i).a := by rw [ha,ha',hpar]
      have hbe : (q i).b=(r i).b := by rw [hb,hb',hpar]
      let p := corner (q (parent i)) (remaining (left i) (right i))
      have hn : orient (q i).a (q i).b p≠0 := by
        have hh := hingeView_nondegenerate (q (parent i)) (left i) (right i)
          (hedge i hip hi) (hqnondeg (parent i) (by omega))
        simpa only [Nondegenerate,hingeView,ha,hb,p] using hh
      have hqdi : InteriorsDisjoint (⟨(q i).a,(q i).b,p⟩ : Triangle K) (q i) := by
        have hh := hingeView_disjoint (q (parent i)) (q i) (left i) (right i)
          (hedge i hip hi) (hqdis (parent i) i (by omega) hi (by omega))
        simpa only [hingeView,ha,hb,p] using hh
      have hrdi : InteriorsDisjoint (⟨(q i).a,(q i).b,p⟩ : Triangle K) (r i) := by
        have hh := hingeView_disjoint (r (parent i)) (r i) (left i) (right i)
          (hedge i hip hi) (hrdis (parent i) i (by omega) hi (by omega))
        simpa only [hingeView,ha,hb,p,hpar] using hh
      have hcm : dot (sub (q i).b (q i).a) (sub (q i).c (q i).a)=
          dot (sub (q i).b (q i).a) (sub (r i).c (q i).a) ∧
          sq (sub (q i).c (q i).a)=sq (sub (r i).c (q i).a) := by
        have hqm := hqmetric i hi
        have hrm := hrmetric i hi
        unfold Realizes at hqm hrm
        rw [← hae,← hbe] at hrm
        exact ⟨hqm.2.1.trans hrm.2.1.symm,hqm.2.2.trans hrm.2.2.symm⟩
      have hrc : orient (q i).a (q i).b (r i).c≠0 := by
        rw [hae,hbe]
        exact hrnondeg i hi
      have hce := disjoint_hinge_unique (q i).a (q i).b p (q i).c (r i).c
        hn (hqnondeg i hi) hrc hcm hqdi (by simpa only [hae,hbe] using hrdi)
      cases hqi : q i
      cases hri : r i
      simp_all

/-- The same retained tree has at most one nonoverlapping development modulo
one global squared-distance isometry, explicitly determined by its root. -/
theorem tree_unique_modulo_isometry (F : Nat) (hF : 0<F)
    (parent : Nat → Nat) (left right : Nat → Fin 3)
    (q r : Nat → Triangle K) (data : Nat → MetricData)
    (hqtree : TreeGlued F parent left right q) (hrtree : TreeGlued F parent left right r)
    (hedge : ∀i, 0<i → i<F → left i≠right i)
    (hvalid : ∀i, i<F → ValidMetric (data i))
    (hdelta : ∀i, i<F → (data i).delta≠0)
    (hqmetric : ∀i, i<F → Realizes (q i) (data i))
    (hrmetric : ∀i, i<F → Realizes (r i) (data i))
    (hqdis : PairwiseDisjoint F q) (hrdis : PairwiseDisjoint F r) :
    (∀i, i<F → q i=mapTriangle (normalize (r 0) (q 0)) (r i)) ∧
    (∀x y, sq (sub (normalize (r 0) (q 0) x) (normalize (r 0) (q 0) y))=
      sq (sub x y)) := by
  have hnq : ∀i, i<F → Nondegenerate (q i) := fun i hi =>
    metric_nondegenerate (q i) (data i) (hvalid i hi) (hdelta i hi) (hqmetric i hi)
  have hnr : ∀i, i<F → Nondegenerate (r i) := fun i hi =>
    metric_nondegenerate (r i) (data i) (hvalid i hi) (hdelta i hi) (hrmetric i hi)
  have hg : RootGram (r 0) (q 0) := by
    obtain ⟨hsq,hpq,htq⟩ := hqmetric 0 hF
    obtain ⟨hsr,hpr,htr⟩ := hrmetric 0 hF
    exact ⟨hsq.trans hsr.symm,hpq.trans hpr.symm,htq.trans htr.symm⟩
  let r' := fun i => mapTriangle (normalize (r 0) (q 0)) (r i)
  have hmr : ∀i, i<F → Realizes (r' i) (data i) := fun i hi =>
    realizes_normalize _ _ _ _ (hnr 0 hF) hg (hrmetric i hi)
  have hnr' : ∀i, i<F → Nondegenerate (r' i) := fun i hi =>
    metric_nondegenerate (r' i) (data i) (hvalid i hi) (hdelta i hi) (hmr i hi)
  have hdr' : PairwiseDisjoint F r' := by
    intro i j hi hj hij
    exact (normalize_disjoint _ _ _ _ (hnr 0 hF) hg).mpr (hrdis i j hi hj hij)
  refine ⟨rooted_tree_unique F parent left right q r' data
    (normalize_root (r 0) (q 0) (hnr 0 hF) hg).symm hqtree
    (tree_map F parent left right r _ hrtree) hedge hqmetric hmr hnq hnr' hqdis hdr', ?_⟩
  exact normalize_squared_distance _ _ (hnr 0 hF) hg

/-- Canonical positive doubled area, independent of the supplied area sign. -/
def positiveDelta (δ : Rat) : Rat := if 0<δ then δ else -δ

/-- Nonzero exact area data has a strictly positive canonical representative. -/
theorem positiveDelta_pos (δ : Rat) (h : δ≠0) : 0<positiveDelta δ := by
  unfold positiveDelta
  split <;> grind

/-- Canonicalizing the area sign does not change the metric identity. -/
theorem positiveDelta_square (δ : Rat) : positiveDelta δ*positiveDelta δ=δ*δ := by
  unfold positiveDelta
  split <;> grind

/-- The literal rational child computation, with no guessed hinge-side bit. -/
def placeChild (parent : Triangle Rat) (left right : Fin 3) (data : MetricData) :
    Triangle Rat :=
  let a := corner parent left
  let b := corner parent right
  let p := corner parent (remaining left right)
  ⟨a,b,oppositeTip a b p data.p (positiveDelta data.delta)⟩

/-- Every admissible rational child is exactly the deterministic computation. -/
theorem placeChild_complete (parent child : Triangle Rat) (left right : Fin 3)
    (data : MetricData) (hedge : left≠right) (hparent : Nondegenerate parent)
    (ha : child.a=corner parent left) (hb : child.b=corner parent right)
    (hvalid : ValidMetric data) (hdelta : data.delta≠0)
    (hmetric : Realizes child data) (hdis : InteriorsDisjoint parent child) :
    child=placeChild parent left right data := by
  have hn := hingeView_nondegenerate parent left right hedge hparent
  have hd := hingeView_disjoint parent child left right hedge hdis
  obtain ⟨hs,hg,ht⟩ := hmetric
  rw [embed_self] at hs hg ht
  have harea : positiveDelta data.delta*positiveDelta data.delta=
      sq (sub child.b child.a)*data.t-data.p*data.p := by
    rw [positiveDelta_square,hs]
    exact hvalid.2
  have htip := oppositeTip_complete child.a child.b
    (corner parent (remaining left right)) child.c data.p data.t (positiveDelta data.delta)
    (by simpa only [Nondegenerate,hingeView,ha,hb] using hn)
    (positiveDelta_pos data.delta hdelta) hg ht harea
    (by
      have hη : (⟨child.a,child.b,child.c⟩ : Triangle Rat)=child := by cases child; rfl
      rw [hη]
      simpa only [hingeView,ha,hb] using hd)
  cases hc : child
  simp_all [placeChild]

/-- Deterministically place faces in their fixed parent-before-child order.
The unprocessed entries have the root value; no certificate is guessed. -/
def canonicalPrefix (root : Triangle Rat) (parent : Nat → Nat)
    (left right : Nat → Fin 3) (data : Nat → MetricData) : Nat → Nat → Triangle Rat
  | 0 => fun _ => root
  | n+1 =>
      let old := canonicalPrefix root parent left right data n
      fun i => if i=n+1 then placeChild (old (parent i)) (left i) (right i) (data i)
        else old i

/-- Every already processed face agrees with any admissible rooted rational
development. All side choices are computed from the fixed tree and metrics. -/
theorem canonicalPrefix_complete (F : Nat) (root : Triangle Rat) (parent : Nat → Nat)
    (left right : Nat → Fin 3) (data : Nat → MetricData) (q : Nat → Triangle Rat)
    (hroot : q 0=root) (htree : TreeGlued F parent left right q)
    (hedge : ∀i, 0<i → i<F → left i≠right i)
    (hvalid : ∀i, i<F → ValidMetric (data i))
    (hdelta : ∀i, i<F → (data i).delta≠0)
    (hmetric : ∀i, i<F → Realizes (q i) (data i))
    (hdis : PairwiseDisjoint F q) :
    ∀n i, i≤n → i<F → canonicalPrefix root parent left right data n i=q i := by
  intro n
  induction n with
  | zero =>
    intro i hi hF
    have hz : i=0 := by omega
    subst i
    exact hroot.symm
  | succ n ih =>
    intro i hi hF
    by_cases he : i=n+1
    · subst i
      have hip : 0<n+1 := by omega
      obtain ⟨hp,ha,hb⟩ := htree (n+1) hip hF
      have hpf : parent (n+1)<F := by omega
      have hold := ih (parent (n+1)) (by omega) hpf
      simp only [canonicalPrefix,ite_true,hold]
      exact (placeChild_complete (q (parent (n+1))) (q (n+1))
        (left (n+1)) (right (n+1)) (data (n+1)) (hedge (n+1) hip hF)
        (metric_nondegenerate _ _ (hvalid _ hpf) (hdelta _ hpf) (hmetric _ hpf)) ha hb
        (hvalid (n+1) hF) (hdelta (n+1) hF) (hmetric (n+1) hF)
        (hdis (parent (n+1)) (n+1) hpf hF (by omega))).symm
    · simp only [canonicalPrefix,ite_eq_right he]
      exact ih i (by omega) hF

/-- The canonical finite layout determined by the root and retained tree. -/
def canonicalLayout (F : Nat) (root : Triangle Rat) (parent : Nat → Nat)
    (left right : Nat → Fin 3) (data : Nat → MetricData) : Nat → Triangle Rat :=
  canonicalPrefix root parent left right data (F-1)

/-- No rational coordinate or denominator witnesses are needed to construct a
given tree's candidate: the deterministic candidate equals every valid one. -/
theorem canonicalLayout_complete (F : Nat) (root : Triangle Rat) (parent : Nat → Nat)
    (left right : Nat → Fin 3) (data : Nat → MetricData) (q : Nat → Triangle Rat)
    (hroot : q 0=root) (htree : TreeGlued F parent left right q)
    (hedge : ∀i, 0<i → i<F → left i≠right i)
    (hvalid : ∀i, i<F → ValidMetric (data i))
    (hdelta : ∀i, i<F → (data i).delta≠0)
    (hmetric : ∀i, i<F → Realizes (q i) (data i))
    (hdis : PairwiseDisjoint F q) :
    ∀i, i<F → canonicalLayout F root parent left right data i=q i := by
  intro i hi
  exact canonicalPrefix_complete F root parent left right data q hroot htree
    hedge hvalid hdelta hmetric hdis (F-1) i (by omega) hi

/-- A nonoverlapping development over any actual ordered field, after the
explicit root isometry, is exactly the rational layout computed from the tree.
The computed candidate passes the complete orientation-independent layout test. -/
theorem canonicalLayout_field_complete (F : Nat) (hF : 0<F)
    (root : Triangle Rat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (data : Nat → MetricData) (q : Nat → Triangle K)
    (hg : RootGram (q 0) (liftTriangle root))
    (htree : TreeGlued F parent left right q)
    (hedge : ∀i, 0<i → i<F → left i≠right i)
    (hvalid : ∀i, i<F → ValidMetric (data i))
    (hdelta : ∀i, i<F → (data i).delta≠0)
    (hmetric : ∀i, i<F → Realizes (q i) (data i))
    (hdis : PairwiseDisjoint F q) :
    (∀i, i<F → mapTriangle (normalize (q 0) (liftTriangle root)) (q i)=
      liftTriangle (canonicalLayout F root parent left right data i)) ∧
    checkLayout F (canonicalLayout F root parent left right data)=true := by
  have hn := metric_nondegenerate (q 0) (data 0) (hvalid 0 hF) (hdelta 0 hF)
    (hmetric 0 hF)
  obtain ⟨r,hr0,hrt,hrm,hrd,hr⟩ := rational_development_complete F hF parent left right
    q data root hn hg htree hvalid hmetric hdis
  have hcan := canonicalLayout_complete F root parent left right data r hr0 hrt hedge
    hvalid hdelta hrm hrd
  constructor
  · intro i hi
    rw [hcan i hi]
    exact hr i hi
  · apply (checkLayout_correct F _).mpr
    constructor
    · intro i hi
      rw [hcan i hi]
      exact metric_nondegenerate (r i) (data i) (hvalid i hi) (hdelta i hi) (hrm i hi)
    · intro i j hi hj hij
      rw [hcan i hi,hcan j hj]
      exact hrd i j hi hj hij

/-- Kernel-checked two-face example: the child is below a counterclockwise
root even when the supplied exact doubled-area representative is negative. -/
theorem canonical_two_face_negative_area :
    let root : Triangle Rat := ⟨(0,0),(1,0),(0,1)⟩
    let data : MetricData := ⟨1,0,1,-1⟩
    let q := canonicalLayout 2 root (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => data)
    (q 1).a=(0,0) ∧ (q 1).b=(1,0) ∧ (q 1).c=(0,-1) ∧ checkLayout 2 q=true := by
  decide +kernel

/-- Kernel-checked reflection example: a clockwise root makes its child lie
above the edge, without any additional orientation or witness bit. -/
theorem canonical_two_face_clockwise :
    let root : Triangle Rat := ⟨(0,0),(1,0),(0,-1)⟩
    let data : MetricData := ⟨1,0,1,1⟩
    let q := canonicalLayout 2 root (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => data)
    (q 1).c=(0,1) ∧ checkLayout 2 q=true := by
  decide +kernel

end ConvexUnfolding.CanonicalTreeUnfolding
