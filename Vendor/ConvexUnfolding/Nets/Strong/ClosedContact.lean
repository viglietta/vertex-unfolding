module

public import ConvexUnfolding.Nets.Strong.MixedFeasibility
public import ConvexUnfolding.Development.RationalDevelopmentCertificate

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Exact closed-contact test for one pair of planar triangles

Module `ConvexUnfolding.Nets.Strong.ClosedContact`.

For a triangle `s`, a *glue mask* `g : Fin 3 → Bool` marks the corners of `s`
that are glued to the other triangle. `InHull s g p` says that `p` is a convex
combination of the marked corners of `s` (barycentric coordinates of `p` vanish
at every unmarked corner); with no marked corner it is false.
`ContactGlued s t g` says that every point of the closed triangle `s` that is
also in the closed triangle `t` lies in `InHull s g`.

Proved, over every ordered field `K`:

* `ccwContact_correct`: for counterclockwise `s`, `t`, the Boolean
  `ccwContact s t g` (at most three mixed Fourier–Motzkin systems: both closed
  triangles plus one strict barycentric inequality at an unmarked corner)
  is `true` exactly when `ContactGlued s t g`;
* `strongPair_correct`: the orientation-independent test
  `strongPair s t g` (reorder both triangles counterclockwise with the inherited
  `RationalDevelopmentCertificate.positiveOrder`, permuting the mask of `s`
  accordingly) is `true` exactly when both triangles are nondegenerate and
  `ContactGlued s t g`;
* `strongPair_lift`, `rational_strongPair_certificate`: the rational test
  decides the field statement for the canonically embedded triangles;
* `contact_map`: injective affine maps preserve and reflect `ContactGlued`.

Nothing about developments, trees or meshes is asserted here.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Strong.ClosedContact

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.LinearFeasibility
open ConvexUnfolding.TriangleDecision ConvexUnfolding.RationalTriangleTransfer
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.AffineNormalization
open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SectionI.Strong.MixedFeasibility

attribute [local instance] Semiring.natCast Ring.intCast

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The barycentric weight of corner `k`. -/
def pick (k : Fin 3) (α β γ : K) : K := if k.val=0 then α else if k.val=1 then β else γ

/-- `p` is a convex combination of the corners of `s` marked by `g`. -/
def InHull (s : Triangle K) (g : Fin 3 → Bool) (p : Point K) : Prop :=
  ∃ α β γ : K, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α+β+γ=1 ∧ p=combination s α β γ ∧
    ∀ k : Fin 3, g k=false → pick k α β γ=0

/-- Closed triangles meet only inside the hull of the marked corners of `s`. -/
def ContactGlued (s t : Triangle K) (g : Fin 3 → Bool) : Prop :=
  ∀ p : Point K, Closed s p → Closed t p → InHull s g p

theorem inHull_closed (s : Triangle K) (g : Fin 3 → Bool) (p : Point K) (h : InHull s g p) :
    Closed s p := by
  obtain ⟨α, β, γ, h1, h2, h3, h4, h5, _⟩ := h
  exact ⟨α, β, γ, h1, h2, h3, h4, h5⟩

/-- The signed area opposite corner `k` (numerator of its barycentric weight). -/
def oppOrient (s : Triangle K) (k : Fin 3) (p : Point K) : K :=
  if k.val=0 then orient s.b s.c p else if k.val=1 then orient s.c s.a p else orient s.a s.b p

theorem oppOrient_combination (s : Triangle K) (k : Fin 3) (α β γ : K) (h : α+β+γ=1) :
    oppOrient s k (combination s α β γ)=pick k α β γ*orient s.a s.b s.c := by
  unfold oppOrient pick
  split
  · exact orient_bc_combination s α β γ h
  · split
    · exact orient_ca_combination s α β γ h
    · exact orient_ab_combination s α β γ h

theorem fin3_cases (k : Fin 3) : k=0 ∨ k=1 ∨ k=2 := by
  match k with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

theorem all3 (f : Fin 3 → Bool) : (f 0 && f 1 && f 2)=true ↔ ∀ k : Fin 3, f k=true := by
  constructor
  · intro h k
    simp only [Bool.and_eq_true] at h
    rcases fin3_cases k with rfl | rfl | rfl
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  · intro h
    simp [h 0, h 1, h 2]

/-! ### The three mixed systems -/

/-- Both closed triangles (`s, t` counterclockwise), with the edge of `s`
opposite corner `k` made strict. -/
def sysFor (s t : Triangle K) (k : Fin 3) : List (Two K × Bool) :=
  [(edge s.a s.b, decide (k.val=2)), (edge s.b s.c, decide (k.val=0)),
   (edge s.c s.a, decide (k.val=1)),
   (edge t.a t.b, false), (edge t.b t.c, false), (edge t.c t.a, false)]

theorem sysFor_holds (s t : Triangle K) (k : Fin 3) (p : Point K) :
    (∀ q ∈ sysFor s t k, Holds q.2 (eval2 q.1 p.1 p.2)) ↔
      WeakEdges s p ∧ WeakEdges t p ∧ 0 < oppOrient s k p := by
  simp only [sysFor, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    eval_edge, Holds, WeakEdges, oppOrient]
  rcases fin3_cases k with rfl | rfl | rfl <;> simp <;> grind

theorem feasible_sysFor_iff (s t : Triangle K) (hs : Counterclockwise s) (ht : Counterclockwise t)
    (k : Fin 3) :
    FeasibleM2 (sysFor s t k) ↔ ∃ p : Point K, Closed s p ∧ Closed t p ∧ 0 < oppOrient s k p := by
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨h1, h2, h3⟩ := (sysFor_holds s t k (x, y)).mp h
    exact ⟨(x, y), (closed_iff_weakEdges s _ hs).mpr h1, (closed_iff_weakEdges t _ ht).mpr h2, h3⟩
  · rintro ⟨p, h1, h2, h3⟩
    exact ⟨p.1, p.2, (sysFor_holds s t k p).mpr
      ⟨(closed_iff_weakEdges s p hs).mp h1, (closed_iff_weakEdges t p ht).mp h2, h3⟩⟩

/-- Semantic content of the systems: no common closed point with positive
weight at an unmarked corner. -/
theorem contactGlued_iff (s t : Triangle K) (hs : Counterclockwise s) (g : Fin 3 → Bool) :
    ContactGlued s t g ↔ ∀ k : Fin 3, g k=false →
      ¬∃ p : Point K, Closed s p ∧ Closed t p ∧ 0 < oppOrient s k p := by
  change 0 < orient s.a s.b s.c at hs
  constructor
  · rintro h k hk ⟨p, hsp, htp, hpos⟩
    obtain ⟨α, β, γ, _, _, _, hsum, rfl, hz⟩ := h p hsp htp
    rw [oppOrient_combination s k α β γ hsum, hz k hk, Semiring.zero_mul] at hpos
    grind
  · intro h p hsp htp
    obtain ⟨α, β, γ, ha, hb, hc, hsum, rfl⟩ := hsp
    refine ⟨α, β, γ, ha, hb, hc, hsum, rfl, ?_⟩
    intro k hk
    have hn := h k hk
    have hnp : ¬ 0 < oppOrient s k (combination s α β γ) := fun hp =>
      hn ⟨_, ⟨α, β, γ, ha, hb, hc, hsum, rfl⟩, htp, hp⟩
    rw [oppOrient_combination s k α β γ hsum] at hnp
    have hk0 : 0 ≤ pick k α β γ := by
      unfold pick; split
      · exact ha
      · split
        · exact hb
        · exact hc
    rcases (show 0 < pick k α β γ ∨ pick k α β γ=0 by grind) with hp | hz
    · exact absurd (OrderedRing.mul_pos hp hs) hnp
    · exact hz

variable [DecidableLT K] [DecidableEq K] [DecidableLE K]

/-- The counterclockwise closed-contact test. -/
def ccwContact (s t : Triangle K) (g : Fin 3 → Bool) : Bool :=
  (g 0 || !check2M (sysFor s t 0)) && (g 1 || !check2M (sysFor s t 1)) &&
    (g 2 || !check2M (sysFor s t 2))

theorem ccwContact_correct (s t : Triangle K) (hs : Counterclockwise s) (ht : Counterclockwise t)
    (g : Fin 3 → Bool) : ccwContact s t g=true ↔ ContactGlued s t g := by
  rw [contactGlued_iff s t hs g, ccwContact,
    all3 (fun k => g k || !check2M (sysFor s t k))]
  apply forall_congr'
  intro k
  rw [← feasible_sysFor_iff s t hs ht k, ← check2M_correct]
  cases g k <;> cases check2M (sysFor s t k) <;> simp

/-! ### Orientation independence -/

/-- The corner permutation of `swap` (exchange `b` and `c`). -/
def swapIdx (k : Fin 3) : Fin 3 := if k.val=1 then 2 else if k.val=2 then 1 else 0

omit [DecidableLT K] [DecidableEq K] [DecidableLE K] in
theorem closed_swap (q : Triangle K) (p : Point K) : Closed (swap q) p ↔ Closed q p := by
  constructor
  · intro ⟨a, b, c, ha, hb, hc, hs, hp⟩
    refine ⟨a, c, b, ha, hc, hb, ?_, ?_⟩
    · grind
    · rw [hp]
      apply Prod.ext <;> unfold combination swap <;> grind
  · intro ⟨a, b, c, ha, hb, hc, hs, hp⟩
    refine ⟨a, c, b, ha, hc, hb, ?_, ?_⟩
    · grind
    · rw [hp]
      apply Prod.ext <;> unfold combination swap <;> grind

omit [DecidableLT K] [DecidableEq K] [DecidableLE K] in
theorem inHull_swap (q : Triangle K) (g : Fin 3 → Bool) (p : Point K) :
    InHull (swap q) (fun k => g (swapIdx k)) p ↔ InHull q g p := by
  constructor
  · intro ⟨a, b, c, ha, hb, hc, hs, hp, hz⟩
    refine ⟨a, c, b, ha, hc, hb, ?_, ?_, ?_⟩
    · grind
    · rw [hp]
      apply Prod.ext <;> unfold combination swap <;> grind
    · intro k hk
      rcases fin3_cases k with rfl | rfl | rfl
      · exact hz 0 hk
      · exact hz 2 hk
      · exact hz 1 hk
  · intro ⟨a, b, c, ha, hb, hc, hs, hp, hz⟩
    refine ⟨a, c, b, ha, hc, hb, ?_, ?_, ?_⟩
    · grind
    · rw [hp]
      apply Prod.ext <;> unfold combination swap <;> grind
    · intro k hk
      rcases fin3_cases k with rfl | rfl | rfl
      · exact hz 0 hk
      · exact hz 2 hk
      · exact hz 1 hk

/-- The mask of `s` read in the corner order of `positiveOrder s`. -/
def orderMask (s : Triangle K) (g : Fin 3 → Bool) : Fin 3 → Bool :=
  if 0<orient s.a s.b s.c then g else fun k => g (swapIdx k)

theorem closed_positiveOrder (q : Triangle K) (p : Point K) :
    Closed (positiveOrder q) p ↔ Closed q p := by
  unfold positiveOrder
  split
  · rfl
  · exact closed_swap q p

theorem inHull_positiveOrder (q : Triangle K) (g : Fin 3 → Bool) (p : Point K) :
    InHull (positiveOrder q) (orderMask q g) p ↔ InHull q g p := by
  unfold positiveOrder orderMask
  split
  · rfl
  · exact inHull_swap q g p

theorem contact_positiveOrder (s t : Triangle K) (g : Fin 3 → Bool) :
    ContactGlued (positiveOrder s) (positiveOrder t) (orderMask s g) ↔ ContactGlued s t g := by
  simp only [ContactGlued, closed_positiveOrder, inHull_positiveOrder]

/-- The orientation-independent exact closed-contact pair test. -/
def strongPair (s t : Triangle K) (g : Fin 3 → Bool) : Bool :=
  decide (Counterclockwise (positiveOrder s) ∧ Counterclockwise (positiveOrder t)) &&
    ccwContact (positiveOrder s) (positiveOrder t) (orderMask s g)

/-- The pair test accepts exactly nondegenerate triangles whose closed sets
meet only inside the hull of the marked corners of `s`. -/
theorem strongPair_correct (s t : Triangle K) (g : Fin 3 → Bool) :
    strongPair s t g=true ↔ Nondegenerate s ∧ Nondegenerate t ∧ ContactGlued s t g := by
  rw [← positiveOrder_counterclockwise, ← positiveOrder_counterclockwise,
    ← contact_positiveOrder s t g]
  unfold strongPair
  by_cases hs : Counterclockwise (positiveOrder s)
  · by_cases ht : Counterclockwise (positiveOrder t)
    · simp [hs, ht, ccwContact_correct _ _ hs ht]
    · simp [hs, ht]
  · simp [hs]

/-! ### Rational lift -/

omit [DecidableLT K] [DecidableEq K] [DecidableLE K] in
theorem embed_nonneg (q : Rat) : 0 ≤ embed (K:=K) q ↔ 0 ≤ q := by
  have h := embed_negative (K:=K) q
  constructor
  · intro hq
    rcases Rat.le_total (a:=0) (b:=q) with h1 | h1
    · exact h1
    · rcases (show q < 0 ∨ q = 0 by grind) with h2 | h2
      · have := h.mpr h2; grind
      · rw [h2]; exact Rat.le_refl
  · intro hq
    have : ¬ q < 0 := by grind
    have : ¬ embed (K:=K) q < 0 := fun h' => this (h.mp h')
    grind

def liftAtom (q : Two Rat × Bool) : Two K × Bool := (liftTwo q.1, q.2)
def liftAtom1 (q : LinearFeasibility.One Rat × Bool) : LinearFeasibility.One K × Bool :=
  (liftOne q.1, q.2)

theorem holdsB_lift (st : Bool) (q : Rat) : holdsB st (embed (K:=K) q)=holdsB st q := by
  simp only [holdsB, embed_nonneg, embed_positive]

theorem check1M_lift (qs : List (LinearFeasibility.One Rat × Bool)) :
    check1M (qs.map (liftAtom1 (K:=K)))=check1M qs := by
  simp only [check1M, List.all_map, Function.comp_def, liftAtom1, liftOne,
    ← embed_mul, ← embed_sub, embed_positive, embed_negative, embed_eq_zero, holdsB_lift]

theorem eliminateM_lift (qs : List (Two Rat × Bool)) :
    eliminateM (qs.map (liftAtom (K:=K)))=(eliminateM qs).map liftAtom1 := by
  simp only [eliminateM, List.filter_map, Function.comp_def, liftAtom, liftTwo,
    embed_eq_zero, embed_positive, embed_negative,
    List.map_map, List.map_append, List.map_flatMap, List.flatMap_map]
  congr 1
  apply congrArg (fun f : Two Rat × Bool → List (LinearFeasibility.One K × Bool) =>
    (qs.filter fun p => decide (0<p.1.a)).flatMap f)
  funext p
  apply List.map_congr_left
  intro n _
  simp only [liftAtom1]
  congr 1
  exact combine_lift p.1 n.1

theorem check2M_lift (qs : List (Two Rat × Bool)) :
    check2M (qs.map (liftAtom (K:=K)))=check2M qs := by
  rw [check2M, eliminateM_lift, check1M_lift, check2M]

theorem sysFor_lift (s t : Triangle Rat) (k : Fin 3) :
    sysFor (liftTriangle (K:=K) s) (liftTriangle t) k=(sysFor s t k).map liftAtom := by
  simp [sysFor, liftAtom, liftTriangle, edge_lift]

theorem ccwContact_lift (s t : Triangle Rat) (g : Fin 3 → Bool) :
    ccwContact (liftTriangle (K:=K) s) (liftTriangle t) g=ccwContact s t g := by
  simp only [ccwContact, sysFor_lift, check2M_lift]

theorem orderMask_lift (s : Triangle Rat) (g : Fin 3 → Bool) :
    orderMask (liftTriangle (K:=K) s) g=orderMask s g := by
  simp only [orderMask, liftTriangle, orient_lift, embed_positive]

theorem strongPair_lift (s t : Triangle Rat) (g : Fin 3 → Bool) :
    strongPair (liftTriangle (K:=K) s) (liftTriangle t) g=strongPair s t g := by
  rw [strongPair, positiveOrder_lift, positiveOrder_lift, orderMask_lift, ccwContact_lift,
    strongPair]
  simp only [counterclockwise_lift]

omit [DecidableLT K] [DecidableEq K] [DecidableLE K] in
/-- The exact rational pair test decides closed contact of the embedded
triangles in any ordered field. -/
theorem rational_strongPair_certificate (s t : Triangle Rat) (g : Fin 3 → Bool) :
    strongPair s t g=true ↔ Nondegenerate (liftTriangle (K:=K) s) ∧
      Nondegenerate (liftTriangle (K:=K) t) ∧
      ContactGlued (liftTriangle (K:=K) s) (liftTriangle t) g := by
  classical
  rw [← strongPair_lift (K:=K), strongPair_correct]

/-! ### Affine transport -/

omit [DecidableLT K] [DecidableEq K] [DecidableLE K] in
theorem closed_map (f : Point K → Point K) (hf : PreservesCombinations f)
    (t : Triangle K) (z : Point K) :
    Closed (mapTriangle f t) z ↔ ∃ p : Point K, Closed t p ∧ f p=z := by
  constructor
  · intro ⟨α, β, γ, hα, hβ, hγ, hs, hz⟩
    refine ⟨combination t α β γ, ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩, ?_⟩
    exact (hf t α β γ hs).trans hz.symm
  · intro ⟨p, ⟨α, β, γ, hα, hβ, hγ, hs, hp⟩, hz⟩
    refine ⟨α, β, γ, hα, hβ, hγ, hs, ?_⟩
    rw [← hz, hp, hf t α β γ hs]

omit [DecidableLT K] [DecidableEq K] [DecidableLE K] in
theorem inHull_map (f : Point K → Point K) (hf : PreservesCombinations f)
    (hinj : ∀ x y : Point K, f x=f y → x=y) (t : Triangle K) (g : Fin 3 → Bool) (p : Point K) :
    InHull (mapTriangle f t) g (f p) ↔ InHull t g p := by
  constructor
  · intro ⟨α, β, γ, hα, hβ, hγ, hs, hz, hk⟩
    refine ⟨α, β, γ, hα, hβ, hγ, hs, ?_, hk⟩
    apply hinj
    rw [hz, hf t α β γ hs]
  · intro ⟨α, β, γ, hα, hβ, hγ, hs, hp, hk⟩
    refine ⟨α, β, γ, hα, hβ, hγ, hs, ?_, hk⟩
    rw [hp, hf t α β γ hs]

omit [DecidableLT K] [DecidableEq K] [DecidableLE K] in
/-- Injective affine maps preserve and reflect closed contact in glued hulls. -/
theorem contact_map (f : Point K → Point K) (hf : PreservesCombinations f)
    (hinj : ∀ x y : Point K, f x=f y → x=y) (s t : Triangle K) (g : Fin 3 → Bool) :
    ContactGlued (mapTriangle f s) (mapTriangle f t) g ↔ ContactGlued s t g := by
  constructor
  · intro h p hsp htp
    have := h (f p) ((closed_map f hf s _).mpr ⟨p, hsp, rfl⟩) ((closed_map f hf t _).mpr ⟨p, htp, rfl⟩)
    exact (inHull_map f hf hinj s g p).mp this
  · intro h z hsz htz
    obtain ⟨p, hp, hpz⟩ := (closed_map f hf s z).mp hsz
    obtain ⟨q, hq, hqz⟩ := (closed_map f hf t z).mp htz
    have he := hinj p q (hpz.trans hqz.symm)
    subst q
    rw [← hpz]
    exact (inHull_map f hf hinj s g p).mpr (h p hp hq)

end ConvexUnfolding.SectionI.Strong.ClosedContact
