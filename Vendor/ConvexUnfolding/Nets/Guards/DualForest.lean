module

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Dual spanning trees of stacked triangulations: the graph theory (Lemma H2.1, generic part)

Faces are elements of an arbitrary type `α` with a vertex-membership relation `mem : α → Nat → Prop`;
a triangulation is a predicate `T : α → Prop`; a *kept-hinge* relation `Kp : Nat → Nat → Prop`
(symmetric) says which vertex pairs are retained hinges. Two distinct faces of `T` are adjacent
(`Adj`) when they share two distinct vertices `u, v` with `Kp u v`. `Conn` = the dual graph is
connected; `Forest` = removing any kept hinge `{u,v}` separates the two faces it joins (acyclicity);
`IntEdge T x y` = `x ≠ y` lie on two distinct faces of `T`. `RimRes n Kp T` says: there is a parent
function `par` and a height `ht` such that every inserted vertex `3 ≤ z < n` has `par z < n`,
`{z, par z}` an interior cut edge, `ht (par z) < ht z`, and conversely every interior cut edge is a
parent edge.

Proved here (axioms `propext`, `Classical.choice`, `Quot.sound` only):
* reachability tools: `reach_symm`, `reach_trans`, `reach_head`, `reach_mono`, `reach_map`
  (contraction), `reach_leaf` (leaf deletion), `reach_lift` (lifting along an expansion);
* `step_good`, `step_claim`: **one stacking step** (insert a fresh vertex `n` into a face `{a,b,c}` of
  `T`, replacing it by `{n,a,b}, {n,b,c}, {n,c,a}`) preserves `Good` (vertex bound, faces determined
  by their vertex sets, every vertex pair on at most two faces) and `Claim` (every connected,
  acyclic, symmetric kept-hinge relation yields `RimRes`). The proof is by cases on the number of
  kept spokes (three: a cycle; two: contract; one: delete the leaf, contract, re-route the cut edge
  through `n`; none: delete two leaves, re-route the two cut edges as a star at `n`);
* `base_good`, `base_claim`: the single face `{0,1,2}`;
* `transfer_claim`: `Claim` transfers along a vertex relabelling that is injective on the vertices,
  between two face predicates whose faces correspond with relabelled vertex sets.

Nothing about the concrete template, guards, masks or geometry is stated here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.H1Cert.Dual

section Graph
variable {α : Type} (mem : α → Nat → Prop)

/-- Two distinct faces of `T` sharing a kept hinge. -/
def Adj (Kp : Nat → Nat → Prop) (T : α → Prop) (f g : α) : Prop :=
  T f ∧ T g ∧ f ≠ g ∧ ∃ u v, u ≠ v ∧ mem f u ∧ mem f v ∧ mem g u ∧ mem g v ∧ Kp u v

/-- Reachability in the dual graph through kept hinges. -/
inductive Reach (Kp : Nat → Nat → Prop) (T : α → Prop) : α → α → Prop
  | refl (f : α) : Reach Kp T f f
  | tail {f g h : α} : Reach Kp T f g → Adj mem Kp T g h → Reach Kp T f h

/-- The dual graph of `T` is connected through kept hinges. -/
def Conn (Kp : Nat → Nat → Prop) (T : α → Prop) : Prop := ∀ f g, T f → T g → Reach mem Kp T f g

/-- Delete the hinge `{u,v}` from `Kp`. -/
def delE (Kp : Nat → Nat → Prop) (u v : Nat) (x y : Nat) : Prop :=
  Kp x y ∧ ¬ (x = u ∧ y = v) ∧ ¬ (x = v ∧ y = u)

/-- The dual graph is acyclic: deleting a kept hinge separates the two faces it joins. -/
def Forest (Kp : Nat → Nat → Prop) (T : α → Prop) : Prop :=
  ∀ f g u v, T f → T g → f ≠ g → u ≠ v → mem f u → mem f v → mem g u → mem g v → Kp u v →
    ¬ Reach mem (delE Kp u v) T f g

/-- `{x,y}` is an interior edge of `T` (on two distinct faces). -/
def IntEdge (T : α → Prop) (x y : Nat) : Prop :=
  x ≠ y ∧ ∃ f g, T f ∧ T g ∧ f ≠ g ∧ mem f x ∧ mem f y ∧ mem g x ∧ mem g y

/-- Symmetric relation. -/
def Symm (Kp : Nat → Nat → Prop) : Prop := ∀ u v, Kp u v → Kp v u

/-- The rim-forest conclusion for the vertices `3 ≤ z < n`. -/
def RimRes (n : Nat) (Kp : Nat → Nat → Prop) (T : α → Prop) : Prop :=
  ∃ par ht : Nat → Nat,
    (∀ z, 3 ≤ z → z < n → par z < n ∧ IntEdge mem T z (par z) ∧ ¬ Kp z (par z) ∧ ht (par z) < ht z) ∧
    (∀ x y, IntEdge mem T x y → ¬ Kp x y → (3 ≤ x ∧ x < n ∧ par x = y) ∨ (3 ≤ y ∧ y < n ∧ par y = x))

/-- Invariants of a stacked triangulation on the vertices `< n`. -/
def Good (n : Nat) (T : α → Prop) : Prop :=
  (∀ g u, T g → mem g u → u < n) ∧
  (∀ g h, T g → T h → (∀ u, mem g u ↔ mem h u) → g = h) ∧
  (∀ x y g h k, x ≠ y → T g → T h → T k → mem g x → mem g y → mem h x → mem h y → mem k x → mem k y →
    g = h ∨ h = k ∨ g = k)

/-- Every connected acyclic symmetric kept-hinge relation gives a rim forest. -/
def Claim (n : Nat) (T : α → Prop) : Prop :=
  ∀ Kp, Symm Kp → Conn mem Kp T → Forest mem Kp T → RimRes mem n Kp T

variable {mem}

theorem adj_symm {Kp : Nat → Nat → Prop} {T : α → Prop} {f g : α} (h : Adj mem Kp T f g) :
    Adj mem Kp T g f := by
  obtain ⟨hf, hg, hne, u, v, huv, h1, h2, h3, h4, hk⟩ := h
  exact ⟨hg, hf, fun e => hne e.symm, u, v, huv, h3, h4, h1, h2, hk⟩

theorem reach_single {Kp : Nat → Nat → Prop} {T : α → Prop} {f g : α} (h : Adj mem Kp T f g) :
    Reach mem Kp T f g := Reach.tail (Reach.refl f) h

theorem reach_trans {Kp : Nat → Nat → Prop} {T : α → Prop} {f g h : α}
    (h1 : Reach mem Kp T f g) (h2 : Reach mem Kp T g h) : Reach mem Kp T f h := by
  induction h2 with
  | refl => exact h1
  | tail _ ha ih => exact Reach.tail ih ha

theorem reach_symm {Kp : Nat → Nat → Prop} {T : α → Prop} {f g : α}
    (h : Reach mem Kp T f g) : Reach mem Kp T g f := by
  induction h with
  | refl => exact Reach.refl _
  | tail _ ha ih => exact reach_trans (reach_single (adj_symm ha)) ih

theorem reach_head {Kp : Nat → Nat → Prop} {T : α → Prop} {f g : α}
    (h : Reach mem Kp T f g) : f = g ∨ ∃ k, Adj mem Kp T f k ∧ Reach mem Kp T k g := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail g h _ ha ih =>
    rcases ih with e | ⟨k, hk, hr⟩
    · subst e; exact Or.inr ⟨h, ha, Reach.refl h⟩
    · exact Or.inr ⟨k, hk, Reach.tail hr ha⟩

theorem reach_mono {Kp Kq : Nat → Nat → Prop} {T U : α → Prop} (hK : ∀ x y, Kp x y → Kq x y)
    (hT : ∀ g, T g → U g) {f g : α} (h : Reach mem Kp T f g) : Reach mem Kq U f g := by
  induction h with
  | refl => exact Reach.refl _
  | tail _ ha ih =>
    obtain ⟨hf, hg, hne, u, v, huv, h1, h2, h3, h4, hk⟩ := ha
    exact Reach.tail ih ⟨hT _ hf, hT _ hg, hne, u, v, huv, h1, h2, h3, h4, hK _ _ hk⟩

/-- Contraction: a map that sends every adjacency to an adjacency or collapses it. -/
theorem reach_map {Kp Kq : Nat → Nat → Prop} {T U : α → Prop} (φ : α → α)
    (hs : ∀ g h, Adj mem Kp T g h → φ g = φ h ∨ Adj mem Kq U (φ g) (φ h))
    {f g : α} (h : Reach mem Kp T f g) : Reach mem Kq U (φ f) (φ g) := by
  induction h with
  | refl => exact Reach.refl _
  | @tail g h _ ha ih =>
    rcases hs g h ha with e | ha'
    · rw [← e]; exact ih
    · exact Reach.tail ih ha'

/-- Leaf deletion: a face with at most one neighbour is avoided by paths between other faces. -/
theorem reach_leaf {Kp : Nat → Nat → Prop} {T : α → Prop} (fl : α)
    (hu : ∀ h h', Adj mem Kp T fl h → Adj mem Kp T fl h' → h = h') {p q : α}
    (hr : Reach mem Kp T p q) (hp : p ≠ fl) :
    (q ≠ fl → Reach mem Kp (fun g => T g ∧ g ≠ fl) p q) ∧
      (∀ h, q = fl → Adj mem Kp T fl h → Reach mem Kp (fun g => T g ∧ g ≠ fl) p h) := by
  induction hr with
  | refl =>
    exact ⟨fun _ => Reach.refl _, fun _ e _ => absurd e hp⟩
  | @tail g q _ ha ih =>
    obtain ⟨hgT, hqT, hgq, u, v, huv, h1, h2, h3, h4, hk⟩ := ha
    refine ⟨fun hq => ?_, fun h e hh => ?_⟩
    · by_cases hg : g = fl
      · subst hg
        exact ih.2 q rfl ⟨hgT, hqT, hgq, u, v, huv, h1, h2, h3, h4, hk⟩
      · exact Reach.tail (ih.1 hg) ⟨⟨hgT, hg⟩, ⟨hqT, hq⟩, hgq, u, v, huv, h1, h2, h3, h4, hk⟩
    · subst e
      have hg : g ≠ q := hgq
      have := hu g h (adj_symm ⟨hgT, hqT, hgq, u, v, huv, h1, h2, h3, h4, hk⟩) hh
      subst this
      exact ih.1 hg

/-- Lifting along an expansion of the face `f` into a connected set `J` of faces. -/
theorem reach_lift {Kq Kp : Nat → Nat → Prop} {T T' : α → Prop} (f : α) (J : α → Prop)
    (hJ : ∀ i k, J i → J k → Reach mem Kp T' i k)
    (hother : ∀ g h, g ≠ f → h ≠ f → Adj mem Kq T g h → Adj mem Kp T' g h)
    (hlift : ∀ h, h ≠ f → Adj mem Kq T f h → ∃ i, J i ∧ Adj mem Kp T' i h) (j0 : α) (hj0 : J j0)
    {g h : α} (hr : Reach mem Kq T g h) :
    ∀ g' h', (g = f → J g') → (g ≠ f → g' = g) → (h = f → J h') → (h ≠ f → h' = h) →
      Reach mem Kp T' g' h' := by
  induction hr with
  | refl =>
    intro g' h' a1 a2 a3 a4
    by_cases hg : g = f
    · exact hJ _ _ (a1 hg) (a3 hg)
    · rw [a2 hg, a4 hg]; exact Reach.refl _
  | @tail m h _ ha ih =>
    intro g' h' a1 a2 a3 a4
    have hmh : m ≠ h := ha.2.2.1
    by_cases hm : m = f
    · have ih' := ih g' j0 a1 a2 (fun _ => hj0) (fun e => absurd hm e)
      have hh : h ≠ f := fun e => hmh (hm.trans e.symm)
      subst hm
      obtain ⟨i, hi, hai⟩ := hlift h hh ha
      rw [a4 hh]
      exact Reach.tail (reach_trans ih' (hJ _ _ hj0 hi)) hai
    · have ih' := ih g' m a1 a2 (fun e => absurd e hm) (fun _ => rfl)
      by_cases hh : h = f
      · subst hh
        obtain ⟨i, hi, hai⟩ := hlift m hm (adj_symm ha)
        exact reach_trans ih' (reach_trans (reach_single (adj_symm hai)) (hJ _ _ hi (a3 rfl)))
      · rw [a4 hh]; exact Reach.tail ih' (hother m h hm hh ha)

theorem ie_symm {T : α → Prop} {x y : Nat} (h : IntEdge mem T x y) : IntEdge mem T y x := by
  obtain ⟨hxy, f, g, hf, hg, hfg, h1, h2, h3, h4⟩ := h
  exact ⟨fun e => hxy e.symm, f, g, hf, hg, hfg, h2, h1, h4, h3⟩

theorem ie_lt {n : Nat} {T : α → Prop} (hG : Good mem n T) {x y : Nat} (h : IntEdge mem T x y) :
    x < n ∧ y < n := by
  obtain ⟨_, f, _, hf, _, _, h1, h2, _, _⟩ := h
  exact ⟨hG.1 f x hf h1, hG.1 f y hf h2⟩

end Graph

/-! ## One stacking step -/

section Step
variable {α : Type} {mem : α → Nat → Prop}

/-- The hypotheses of one stacking step: `T'` is `T` with the face `f = {a,b,c}` replaced by
`f1 = {n,a,b}`, `f2 = {n,b,c}`, `f3 = {n,c,a}`, `n` fresh. -/
def StepGeom (mem : α → Nat → Prop) (T T' : α → Prop) (f f1 f2 f3 : α) (a b c n : Nat) : Prop :=
  (∀ u, mem f u ↔ u = a ∨ u = b ∨ u = c) ∧ (∀ u, mem f1 u ↔ u = n ∨ u = a ∨ u = b) ∧
  (∀ u, mem f2 u ↔ u = n ∨ u = b ∨ u = c) ∧ (∀ u, mem f3 u ↔ u = n ∨ u = c ∨ u = a) ∧
  (∀ g, T' g ↔ (T g ∧ g ≠ f) ∨ g = f1 ∨ g = f2 ∨ g = f3) ∧
  a < n ∧ b < n ∧ c < n ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ 3 ≤ n ∧ T f ∧ Good mem n T

variable {T T' : α → Prop} {f f1 f2 f3 : α} {a b c n : Nat}

theorem StepGeom.rot (H : StepGeom mem T T' f f1 f2 f3 a b c n) :
    StepGeom mem T T' f f2 f3 f1 b c a n := by
  obtain ⟨hf, h1, h2, h3, hT', ha, hb, hc, hab, hbc, hca, hn, hTf, hG⟩ := H
  refine ⟨fun u => ?_, h2, h3, h1, fun g => ?_, hb, hc, ha, hbc, hca, hab, hn, hTf, hG⟩
  · rw [hf u]; omega
  · rw [hT' g]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rintro (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)

section Facts
variable (H : StepGeom mem T T' f f1 f2 f3 a b c n)
include H

theorem sg_old (g : α) (hg : T g) : ¬ mem g n := fun h => by
  have := H.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g n hg h; omega

theorem sg_f1 : mem f1 n ∧ mem f1 a ∧ mem f1 b ∧ ¬ mem f1 c := by
  obtain ⟨_, h1, _, _, _, ha, hb, hc, hab, hbc, hca, _⟩ := H
  refine ⟨(h1 n).2 (Or.inl rfl), (h1 a).2 (Or.inr (Or.inl rfl)), (h1 b).2 (Or.inr (Or.inr rfl)),
    fun h => ?_⟩
  have := (h1 c).1 h; omega

theorem sg_f2 : mem f2 n ∧ mem f2 b ∧ mem f2 c ∧ ¬ mem f2 a := by
  obtain ⟨_, _, h2, _, _, ha, hb, hc, hab, hbc, hca, _⟩ := H
  refine ⟨(h2 n).2 (Or.inl rfl), (h2 b).2 (Or.inr (Or.inl rfl)), (h2 c).2 (Or.inr (Or.inr rfl)),
    fun h => ?_⟩
  have := (h2 a).1 h; omega

theorem sg_f3 : mem f3 n ∧ mem f3 c ∧ mem f3 a ∧ ¬ mem f3 b := by
  obtain ⟨_, _, _, h3, _, ha, hb, hc, hab, hbc, hca, _⟩ := H
  refine ⟨(h3 n).2 (Or.inl rfl), (h3 c).2 (Or.inr (Or.inl rfl)), (h3 a).2 (Or.inr (Or.inr rfl)),
    fun h => ?_⟩
  have := (h3 b).1 h; omega

theorem sg_fmem : mem f a ∧ mem f b ∧ mem f c := by
  obtain ⟨hf, _⟩ := H
  exact ⟨(hf a).2 (Or.inl rfl), (hf b).2 (Or.inr (Or.inl rfl)), (hf c).2 (Or.inr (Or.inr rfl))⟩

theorem sg_ne : f1 ≠ f2 ∧ f2 ≠ f3 ∧ f1 ≠ f3 := by
  refine ⟨fun e => (sg_f2 H).2.2.2 (e ▸ (sg_f1 H).2.1), fun e => (sg_f3 H).2.2.2 (e ▸ (sg_f2 H).2.1),
    fun e => (sg_f3 H).2.2.2 (e ▸ (sg_f1 H).2.2.1)⟩

/-- Old faces are not new faces. -/
theorem sg_old_ne (g : α) (hg : T g) : g ≠ f1 ∧ g ≠ f2 ∧ g ≠ f3 := by
  refine ⟨fun e => sg_old H g hg (e ▸ (sg_f1 H).1), fun e => sg_old H g hg (e ▸ (sg_f2 H).1),
    fun e => sg_old H g hg (e ▸ (sg_f3 H).1)⟩

theorem sg_Tf : T f := H.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem sg_new_ne_f : f1 ≠ f ∧ f2 ≠ f ∧ f3 ≠ f := by
  have := sg_old_ne H f (sg_Tf H)
  exact ⟨fun e => this.1 e.symm, fun e => this.2.1 e.symm, fun e => this.2.2 e.symm⟩

theorem sg_T' (g : α) : T' g ↔ (T g ∧ g ≠ f) ∨ g = f1 ∨ g = f2 ∨ g = f3 := H.2.2.2.2.1 g

theorem sg_T'new : T' f1 ∧ T' f2 ∧ T' f3 :=
  ⟨(sg_T' H f1).2 (Or.inr (Or.inl rfl)), (sg_T' H f2).2 (Or.inr (Or.inr (Or.inl rfl))),
    (sg_T' H f3).2 (Or.inr (Or.inr (Or.inr rfl)))⟩

theorem sg_T'old (g : α) (hg : T g) (hgf : g ≠ f) : T' g := (sg_T' H g).2 (Or.inl ⟨hg, hgf⟩)

/-- A face of `T'` containing `n` is new. -/
theorem sg_n_new (g : α) (hg : T' g) (hn : mem g n) : g = f1 ∨ g = f2 ∨ g = f3 := by
  rcases (sg_T' H g).1 hg with h | h
  · exact absurd hn (sg_old H g h.1)
  · exact h

/-- Members of a new face other than `n` are members of `f`. -/
theorem sg_new_sub (g : α) (hg : g = f1 ∨ g = f2 ∨ g = f3) (x : Nat) (hx : mem g x) (hxn : x ≠ n) :
    mem f x := by
  obtain ⟨hf, h1, h2, h3, _⟩ := H
  rcases hg with rfl | rfl | rfl
  · have := (h1 x).1 hx; exact (hf x).2 (by omega)
  · have := (h2 x).1 hx; exact (hf x).2 (by omega)
  · have := (h3 x).1 hx; exact (hf x).2 (by omega)

/-- Two distinct new faces share no two vertices other than `n`. -/
theorem sg_new_two (g h : α) (hg : g = f1 ∨ g = f2 ∨ g = f3) (hh : h = f1 ∨ h = f2 ∨ h = f3)
    (hgh : g ≠ h) (x y : Nat) (hxy : x ≠ y) (h1x : mem g x) (h1y : mem g y) (h2x : mem h x)
    (h2y : mem h y) : x = n ∨ y = n := by
  obtain ⟨_, h1, h2, h3, _, ha, hb, hc, hab, hbc, hca, _⟩ := H
  rcases hg with rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hgh
    | (have e1 := (h1 x).1; have e2 := (h2 x).1; have e3 := (h3 x).1
       have e4 := (h1 y).1; have e5 := (h2 y).1; have e6 := (h3 y).1
       first
        | (have := e1 h1x; have := e2 h2x; have := e4 h1y; have := e5 h2y; omega)
        | (have := e1 h1x; have := e3 h2x; have := e4 h1y; have := e6 h2y; omega)
        | (have := e2 h1x; have := e1 h2x; have := e5 h1y; have := e4 h2y; omega)
        | (have := e2 h1x; have := e3 h2x; have := e5 h1y; have := e6 h2y; omega)
        | (have := e3 h1x; have := e1 h2x; have := e6 h1y; have := e4 h2y; omega)
        | (have := e3 h1x; have := e2 h2x; have := e6 h1y; have := e5 h2y; omega))

/-- Every edge of `f` lies on a new face. -/
theorem sg_cover (x y : Nat) (hxy : x ≠ y) (hx : mem f x) (hy : mem f y) :
    ∃ i, (i = f1 ∨ i = f2 ∨ i = f3) ∧ mem i x ∧ mem i y := by
  obtain ⟨hf, h1, h2, h3, _⟩ := H
  have ex := (hf x).1 hx; have ey := (hf y).1 hy
  rcases ex with rfl | rfl | rfl <;> rcases ey with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hxy
    | exact ⟨f1, Or.inl rfl, (h1 _).2 (by omega), (h1 _).2 (by omega)⟩
    | exact ⟨f2, Or.inr (Or.inl rfl), (h2 _).2 (by omega), (h2 _).2 (by omega)⟩
    | exact ⟨f3, Or.inr (Or.inr rfl), (h3 _).2 (by omega), (h3 _).2 (by omega)⟩

/-- Interior edges away from `n` are unchanged. -/
theorem sg_ie_old (x y : Nat) (hx : x ≠ n) (hy : y ≠ n) :
    IntEdge mem T' x y ↔ IntEdge mem T x y := by
  constructor
  · rintro ⟨hxy, g, h, hg, hh, hgh, h1, h2, h3, h4⟩
    refine ⟨hxy, ?_⟩
    rcases (sg_T' H g).1 hg with hg' | hg' <;> rcases (sg_T' H h).1 hh with hh' | hh'
    · exact ⟨g, h, hg'.1, hh'.1, hgh, h1, h2, h3, h4⟩
    · exact ⟨g, f, hg'.1, sg_Tf H, hg'.2, h1, h2, sg_new_sub H h hh' x h3 hx,
        sg_new_sub H h hh' y h4 hy⟩
    · exact ⟨f, h, sg_Tf H, hh'.1, fun e => hh'.2 e.symm, sg_new_sub H g hg' x h1 hx,
        sg_new_sub H g hg' y h2 hy, h3, h4⟩
    · rcases sg_new_two H g h hg' hh' hgh x y hxy h1 h2 h3 h4 with e | e
      · exact absurd e hx
      · exact absurd e hy
  · rintro ⟨hxy, g, h, hg, hh, hgh, h1, h2, h3, h4⟩
    refine ⟨hxy, ?_⟩
    by_cases hgf : g = f
    · subst hgf
      obtain ⟨i, hi, hix, hiy⟩ := sg_cover H x y hxy h1 h2
      have hhf : h ≠ g := fun e => hgh e.symm
      refine ⟨i, h, ?_, sg_T'old H h hh hhf, ?_, hix, hiy, h3, h4⟩
      · rcases hi with rfl | rfl | rfl
        · exact (sg_T'new H).1
        · exact (sg_T'new H).2.1
        · exact (sg_T'new H).2.2
      · intro e; subst e
        rcases hi with rfl | rfl | rfl
        · exact (sg_old_ne H _ hh).1 rfl
        · exact (sg_old_ne H _ hh).2.1 rfl
        · exact (sg_old_ne H _ hh).2.2 rfl
    · by_cases hhf : h = f
      · subst hhf
        obtain ⟨i, hi, hix, hiy⟩ := sg_cover H x y hxy h3 h4
        refine ⟨g, i, sg_T'old H g hg hgf, ?_, ?_, h1, h2, hix, hiy⟩
        · rcases hi with rfl | rfl | rfl
          · exact (sg_T'new H).1
          · exact (sg_T'new H).2.1
          · exact (sg_T'new H).2.2
        · intro e; subst e
          rcases hi with rfl | rfl | rfl
          · exact (sg_old_ne H _ hg).1 rfl
          · exact (sg_old_ne H _ hg).2.1 rfl
          · exact (sg_old_ne H _ hg).2.2 rfl
      · exact ⟨g, h, sg_T'old H g hg hgf, sg_T'old H h hh hhf, hgh, h1, h2, h3, h4⟩

/-- The interior edges at `n` are the three spokes. -/
theorem sg_ie_new (y : Nat) : IntEdge mem T' n y ↔ (y = a ∨ y = b ∨ y = c) := by
  have hab := H.2.2.2.2.2.2.2.2.1
  have hbc := H.2.2.2.2.2.2.2.2.2.1
  have hca := H.2.2.2.2.2.2.2.2.2.2.1
  have hla := H.2.2.2.2.2.1
  have hlb := H.2.2.2.2.2.2.1
  have hlc := H.2.2.2.2.2.2.2.1
  constructor
  · rintro ⟨hny, g, h, hg, hh, hgh, h1, h2, h3, h4⟩
    have hy : y ≠ n := fun e => hny e.symm
    have := (H.1 y).1 (sg_new_sub H g (sg_n_new H g hg h1) y h2 hy)
    exact this
  · intro hy
    have hny : n ≠ y := by omega
    refine ⟨hny, ?_⟩
    have F1 := sg_f1 H; have F2 := sg_f2 H; have F3 := sg_f3 H; have NE := sg_ne H
    have TN := sg_T'new H
    rcases hy with rfl | rfl | rfl
    · exact ⟨f1, f3, TN.1, TN.2.2, NE.2.2, F1.1, F1.2.1, F3.1, F3.2.2.1⟩
    · exact ⟨f1, f2, TN.1, TN.2.1, NE.1, F1.1, F1.2.2.1, F2.1, F2.2.1⟩
    · exact ⟨f2, f3, TN.2.1, TN.2.2, NE.2.1, F2.1, F2.2.2.1, F3.1, F3.2.1⟩

/-- `Good` is preserved. -/
theorem step_good : Good mem (n + 1) T' := by
  have H0 := H
  obtain ⟨hf, h1, h2, h3, hT', ha, hb, hc, hab, hbc, hca, hn, hTf, hV, hI, hM⟩ := H0
  have F1 := sg_f1 H; have F2 := sg_f2 H; have F3 := sg_f3 H; have NE := sg_ne H
  refine ⟨fun g u hg hu => ?_, fun g h hg hh he => ?_, ?_⟩
  · rcases (hT' g).1 hg with hg' | rfl | rfl | rfl
    · have := hV g u hg'.1 hu; omega
    · have := (h1 u).1 hu; omega
    · have := (h2 u).1 hu; omega
    · have := (h3 u).1 hu; omega
  · rcases (hT' g).1 hg with hg' | hg' <;> rcases (hT' h).1 hh with hh' | hh'
    · exact hI g h hg'.1 hh'.1 he
    · exfalso; apply sg_old H g hg'.1
      rcases hh' with rfl | rfl | rfl
      · exact (he n).2 F1.1
      · exact (he n).2 F2.1
      · exact (he n).2 F3.1
    · exfalso; apply sg_old H h hh'.1
      rcases hg' with rfl | rfl | rfl
      · exact (he n).1 F1.1
      · exact (he n).1 F2.1
      · exact (he n).1 F3.1
    · rcases hg' with rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl
      all_goals first
        | rfl
        | exact absurd ((he a).1 F1.2.1) F2.2.2.2
        | exact absurd ((he b).1 F1.2.2.1) F3.2.2.2
        | exact absurd ((he a).2 F1.2.1) F2.2.2.2
        | exact absurd ((he b).2 F2.2.1) F3.2.2.2
        | exact absurd ((he b).2 F1.2.2.1) F3.2.2.2
        | exact absurd ((he b).1 F2.2.1) F3.2.2.2
  · intro x y g h k hxy hg hh hk gx gy hx hy kx ky
    -- φ-images in `T`
    by_cases hxn : x = n
    · subst hxn
      have ng := sg_n_new H g hg gx; have nh := sg_n_new H h hh hx; have nk := sg_n_new H k hk kx
      have hyn : y ≠ x := fun e => hxy e.symm
      have g' := sg_new_sub H g ng y gy hyn; have h' := sg_new_sub H h nh y hy hyn
      have k' := sg_new_sub H k nk y ky hyn
      have ey := (hf y).1 g'
      rcases ng with rfl | rfl | rfl <;> rcases nh with rfl | rfl | rfl <;>
        rcases nk with rfl | rfl | rfl
      all_goals first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)
        | (exfalso
           have q1 := (h1 y).1; have q2 := (h2 y).1; have q3 := (h3 y).1
           first
            | (have := q1 gy; have := q2 hy; have := q3 ky; omega)
            | (have := q1 gy; have := q3 hy; have := q2 ky; omega)
            | (have := q2 gy; have := q1 hy; have := q3 ky; omega)
            | (have := q2 gy; have := q3 hy; have := q1 ky; omega)
            | (have := q3 gy; have := q1 hy; have := q2 ky; omega)
            | (have := q3 gy; have := q2 hy; have := q1 ky; omega))
    · by_cases hyn : y = n
      · subst hyn
        have ng := sg_n_new H g hg gy; have nh := sg_n_new H h hh hy; have nk := sg_n_new H k hk ky
        rcases ng with rfl | rfl | rfl <;> rcases nh with rfl | rfl | rfl <;>
          rcases nk with rfl | rfl | rfl
        all_goals first
          | exact Or.inl rfl
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr rfl)
          | (exfalso
             have q1 := (h1 x).1; have q2 := (h2 x).1; have q3 := (h3 x).1
             first
              | (have := q1 gx; have := q2 hx; have := q3 kx; omega)
              | (have := q1 gx; have := q3 hx; have := q2 kx; omega)
              | (have := q2 gx; have := q1 hx; have := q3 kx; omega)
              | (have := q2 gx; have := q3 hx; have := q1 kx; omega)
              | (have := q3 gx; have := q1 hx; have := q2 kx; omega)
              | (have := q3 gx; have := q2 hx; have := q1 kx; omega))
      · -- neither is `n`: at most one of `g, h, k` is new, else two new faces share `x, y`
        have two : ∀ p q, (p = f1 ∨ p = f2 ∨ p = f3) → (q = f1 ∨ q = f2 ∨ q = f3) →
            mem p x → mem p y → mem q x → mem q y → p = q := by
          intro p q hp hq px py qx qy
          by_cases e : p = q
          · exact e
          · rcases sg_new_two H p q hp hq e x y hxy px py qx qy with e' | e'
            · exact absurd e' hxn
            · exact absurd e' hyn
        -- map each face to `T`
        have img : ∀ p, T' p → mem p x → mem p y → (T p ∧ p ≠ f) ∨ (p = f1 ∨ p = f2 ∨ p = f3) :=
          fun p hp _ _ => (hT' p).1 hp
        rcases img g hg gx gy with g' | g' <;> rcases img h hh hx hy with h' | h' <;>
          rcases img k hk kx ky with k' | k'
        · exact hM x y g h k hxy g'.1 h'.1 k'.1 gx gy hx hy kx ky
        · rcases hM x y g h f hxy g'.1 h'.1 hTf gx gy hx hy (sg_new_sub H k k' x kx hxn)
            (sg_new_sub H k k' y ky hyn) with e | e | e
          · exact Or.inl e
          · exact absurd e h'.2
          · exact absurd e g'.2
        · rcases hM x y g f k hxy g'.1 hTf k'.1 gx gy (sg_new_sub H h h' x hx hxn)
            (sg_new_sub H h h' y hy hyn) kx ky with e | e | e
          · exact absurd e g'.2
          · exact absurd e.symm k'.2
          · exact Or.inr (Or.inr e)
        · exact Or.inr (Or.inl (two h k h' k' hx hy kx ky))
        · rcases hM x y f h k hxy hTf h'.1 k'.1 (sg_new_sub H g g' x gx hxn)
            (sg_new_sub H g g' y gy hyn) hx hy kx ky with e | e | e
          · exact absurd e.symm h'.2
          · exact Or.inr (Or.inl e)
          · exact absurd e.symm k'.2
        · exact Or.inr (Or.inr (two g k g' k' gx gy kx ky))
        · exact Or.inl (two g h g' h' gx gy hx hy)
        · exact Or.inl (two g h g' h' gx gy hx hy)

end Facts

/-! ### Contraction and lifting between `T'` and `T` -/

open Classical in
/-- The contraction map: new faces go to `f`. -/
noncomputable def phiS (f f1 f2 f3 : α) (g : α) : α := if g = f1 ∨ g = f2 ∨ g = f3 then f else g

theorem phiS_new {f f1 f2 f3 g : α} (h : g = f1 ∨ g = f2 ∨ g = f3) : phiS f f1 f2 f3 g = f := by
  unfold phiS; split
  · rfl
  · contradiction

theorem phiS_old {f f1 f2 f3 g : α} (h : ¬ (g = f1 ∨ g = f2 ∨ g = f3)) : phiS f f1 f2 f3 g = g := by
  unfold phiS; split
  · contradiction
  · rfl

section Maps
variable (H : StepGeom mem T T' f f1 f2 f3 a b c n)
include H

theorem sg_old_notnew {g : α} (hg : T g) : ¬ (g = f1 ∨ g = f2 ∨ g = f3) := by
  have := sg_old_ne H g hg
  rintro (e | e | e)
  · exact this.1 e
  · exact this.2.1 e
  · exact this.2.2 e

/-- Contraction of a sub-triangulation `T1 ⊆ T'` onto `T`. -/
theorem sg_map_reach {Kp Kq : Nat → Nat → Prop} (T1 : α → Prop) (hT1 : ∀ g, T1 g → T' g)
    (hK : ∀ g h x y, T1 g → T1 h → g ≠ h → x ≠ y → mem g x → mem g y → mem h x → mem h y → Kp x y →
      phiS f f1 f2 f3 g ≠ phiS f f1 f2 f3 h → Kq x y)
    {g h : α} (hr : Reach mem Kp T1 g h) :
    Reach mem Kq T (phiS f f1 f2 f3 g) (phiS f f1 f2 f3 h) := by
  refine reach_map _ (fun g h ha => ?_) hr
  by_cases e : phiS f f1 f2 f3 g = phiS f f1 f2 f3 h
  · exact Or.inl e
  · right
    obtain ⟨hg, hh, hgh, x, y, hxy, h1, h2, h3, h4, hk⟩ := ha
    have hq := hK g h x y hg hh hgh hxy h1 h2 h3 h4 hk e
    have img : ∀ p, T' p → mem p x → mem p y → (p = f1 ∨ p = f2 ∨ p = f3 → x ≠ n ∧ y ≠ n) →
        T (phiS f f1 f2 f3 p) ∧ mem (phiS f f1 f2 f3 p) x ∧ mem (phiS f f1 f2 f3 p) y := by
      intro p hp px py hn
      by_cases hs : p = f1 ∨ p = f2 ∨ p = f3
      · rw [phiS_new hs]
        exact ⟨sg_Tf H, sg_new_sub H p hs x px (hn hs).1, sg_new_sub H p hs y py (hn hs).2⟩
      · rw [phiS_old hs]
        rcases (sg_T' H p).1 hp with hp' | hp'
        · exact ⟨hp'.1, px, py⟩
        · exact absurd hp' hs
    -- if one side is new and the other old, then `x, y ≠ n`; both new is excluded by `e`
    have hxn : (g = f1 ∨ g = f2 ∨ g = f3) ∨ (h = f1 ∨ h = f2 ∨ h = f3) → x ≠ n ∧ y ≠ n := by
      intro hs
      by_cases hgs : g = f1 ∨ g = f2 ∨ g = f3
      · by_cases hhs : h = f1 ∨ h = f2 ∨ h = f3
        · exact absurd (by rw [phiS_new hgs, phiS_new hhs]) e
        · rcases (sg_T' H h).1 (hT1 h hh) with hh' | hh'
          · exact ⟨fun ex => sg_old H h hh'.1 (ex ▸ h3), fun ey => sg_old H h hh'.1 (ey ▸ h4)⟩
          · exact absurd hh' hhs
      · rcases hs with hs | hs
        · exact absurd hs hgs
        · rcases (sg_T' H g).1 (hT1 g hg) with hg' | hg'
          · exact ⟨fun ex => sg_old H g hg'.1 (ex ▸ h1), fun ey => sg_old H g hg'.1 (ey ▸ h2)⟩
          · exact absurd hg' hgs
    have Ig := img g (hT1 g hg) h1 h2 (fun hs => hxn (Or.inl hs))
    have Ih := img h (hT1 h hh) h3 h4 (fun hs => hxn (Or.inr hs))
    exact ⟨Ig.1, Ih.1, e, x, y, hxy, Ig.2.1, Ig.2.2, Ih.2.1, Ih.2.2, hq⟩

/-- Connectivity goes down from a sub-triangulation `T1 ⊆ T'` containing `f1` and the old faces. -/
theorem sg_conn_down {Kp Kq : Nat → Nat → Prop} (T1 : α → Prop) (hT1 : ∀ g, T1 g → T' g)
    (hK : ∀ g h x y, T1 g → T1 h → g ≠ h → x ≠ y → mem g x → mem g y → mem h x → mem h y → Kp x y →
      phiS f f1 f2 f3 g ≠ phiS f f1 f2 f3 h → Kq x y)
    (hR : ∀ g h, T1 g → T1 h → Reach mem Kp T1 g h) (h1 : T1 f1) (hold : ∀ g, T g → g ≠ f → T1 g) :
    Conn mem Kq T := by
  have lift : ∀ p, T p → ∃ p', T1 p' ∧ phiS f f1 f2 f3 p' = p := by
    intro p hp
    by_cases e : p = f
    · exact ⟨f1, h1, by rw [phiS_new (Or.inl rfl), e]⟩
    · exact ⟨p, hold p hp e, phiS_old (sg_old_notnew H hp)⟩
  intro p q hp hq
  obtain ⟨p', hp', rfl⟩ := lift p hp
  obtain ⟨q', hq', rfl⟩ := lift q hq
  exact sg_map_reach H T1 hT1 hK (hR p' q' hp' hq')

/-- Acyclicity goes down when `f` expands into a connected set `J` of new faces covering the
`Kq`-kept edges of `f`. -/
theorem sg_forest_down {Kp Kq : Nat → Nat → Prop} (hKq : ∀ x y, Kq x y → Kp x y)
    (J : α → Prop) (hJS : ∀ i, J i → i = f1 ∨ i = f2 ∨ i = f3)
    (hJ0 : ∃ j0, J j0)
    (hJ : ∀ u v, u < n → v < n → ∀ i k, J i → J k → Reach mem (delE Kp u v) T' i k)
    (hcov : ∀ x y, x ≠ y → mem f x → mem f y → Kq x y → ∃ i, J i ∧ mem i x ∧ mem i y)
    (hF : Forest mem Kp T') : Forest mem Kq T := by
  have hV := H.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have JT : ∀ i, J i → T' i := fun i hi => by
    rcases hJS i hi with rfl | rfl | rfl
    · exact (sg_T'new H).1
    · exact (sg_T'new H).2.1
    · exact (sg_T'new H).2.2
  intro f0 g0 u v hf0 hg0 hne huv f0u f0v g0u g0v hk hr
  have hun : u < n := hV f0 u hf0 f0u
  have hvn : v < n := hV f0 v hf0 f0v
  have hother : ∀ g h, g ≠ f → h ≠ f → Adj mem (delE Kq u v) T g h → Adj mem (delE Kp u v) T' g h := by
    rintro g h hg hh ⟨hgT, hhT, hgh, x, y, hxy, h1, h2, h3, h4, hk, hk2⟩
    exact ⟨sg_T'old H g hgT hg, sg_T'old H h hhT hh, hgh, x, y, hxy, h1, h2, h3, h4, hKq _ _ hk, hk2⟩
  have hlift : ∀ h, h ≠ f → Adj mem (delE Kq u v) T f h → ∃ i, J i ∧ Adj mem (delE Kp u v) T' i h := by
    rintro h hh ⟨_, hhT, _, x, y, hxy, h1, h2, h3, h4, hk, hk2⟩
    obtain ⟨i, hi, ix, iy⟩ := hcov x y hxy h1 h2 hk
    refine ⟨i, hi, JT i hi, sg_T'old H h hhT hh, ?_, x, y, hxy, ix, iy, h3, h4, hKq _ _ hk, hk2⟩
    intro e; subst e
    have := sg_old_notnew H hhT; exact this (hJS _ hi)
  -- endpoints in `T'`
  have pick : ∀ p, T p → mem p u → mem p v → ∃ p', T' p' ∧ mem p' u ∧ mem p' v ∧
      (p = f → J p') ∧ (p ≠ f → p' = p) := by
    intro p hp pu pv
    by_cases e : p = f
    · subst e
      obtain ⟨i, hi, iu, iv⟩ := hcov u v huv pu pv hk
      exact ⟨i, JT i hi, iu, iv, fun _ => hi, fun h => absurd rfl h⟩
    · exact ⟨p, sg_T'old H p hp e, pu, pv, fun h => absurd h e, fun _ => rfl⟩
  obtain ⟨f0', hf0', f0u', f0v', a1, a2⟩ := pick f0 hf0 f0u f0v
  obtain ⟨g0', hg0', g0u', g0v', a3, a4⟩ := pick g0 hg0 g0u g0v
  obtain ⟨j0, hj0⟩ := hJ0
  have hr' := reach_lift f J (hJ u v hun hvn) hother hlift j0 hj0 hr f0' g0' a1 a2 a3 a4
  have hne' : f0' ≠ g0' := by
    intro e
    by_cases ef : f0 = f
    · have hg : g0 ≠ f := fun eg => hne (ef.trans eg.symm)
      have e2 : g0' = g0 := a4 hg
      have hs := hJS f0' (a1 ef)
      rw [e, e2] at hs
      exact sg_old_notnew H hg0 hs
    · have e1 : f0' = f0 := a2 ef
      by_cases eg : g0 = f
      · have hs := hJS g0' (a3 eg)
        rw [← e, e1] at hs
        exact sg_old_notnew H hf0 hs
      · have e2 : g0' = g0 := a4 eg
        exact hne (e1.symm.trans (e.trans e2))
  exact hF f0' g0' u v hf0' hg0' hne' huv f0u' f0v' g0u' g0v' (hKq _ _ hk) hr'

end Maps

/-! ### Re-rooting the parent function -/

open Classical in
/-- The new parent function: `n ↦ r`, the vertices of `Sx` ↦ `n`, otherwise unchanged. -/
noncomputable def newPar (n r : Nat) (Sx : Nat → Prop) (par0 : Nat → Nat) (z : Nat) : Nat :=
  if z = n then r else if Sx z then n else par0 z

/-- The new height: doubled, with `n` just above its parent `r`. -/
def newHt (n r : Nat) (ht0 : Nat → Nat) (z : Nat) : Nat := if z = n then 2 * ht0 r + 1 else 2 * ht0 z

theorem newPar_n {n r : Nat} {Sx : Nat → Prop} {par0 : Nat → Nat} : newPar n r Sx par0 n = r := by
  simp [newPar]

theorem newPar_S {n r z : Nat} {Sx : Nat → Prop} {par0 : Nat → Nat} (hz : z ≠ n) (hs : Sx z) :
    newPar n r Sx par0 z = n := by
  simp [newPar, hz, hs]

theorem newPar_o {n r z : Nat} {Sx : Nat → Prop} {par0 : Nat → Nat} (hz : z ≠ n) (hs : ¬ Sx z) :
    newPar n r Sx par0 z = par0 z := by
  simp [newPar, hz, hs]

theorem newHt_n {n r : Nat} {ht0 : Nat → Nat} : newHt n r ht0 n = 2 * ht0 r + 1 := by simp [newHt]

theorem newHt_o {n r z : Nat} {ht0 : Nat → Nat} (hz : z ≠ n) : newHt n r ht0 z = 2 * ht0 z := by
  simp [newHt, hz]

theorem delE_symm {Kp : Nat → Nat → Prop} (hS : Symm Kp) (u v : Nat) : Symm (delE Kp u v) := by
  rintro x y ⟨hk, h1, h2⟩
  exact ⟨hS _ _ hk, fun ⟨e1, e2⟩ => h2 ⟨e2, e1⟩, fun ⟨e1, e2⟩ => h1 ⟨e2, e1⟩⟩

section Cases
variable (H : StepGeom mem T T' f f1 f2 f3 a b c n)
include H

/-- Recombination: the parent function of `T'` from that of `T`. -/
theorem sg_recomb {Kp Kq : Nat → Nat → Prop} (hS : Symm Kp) (hKq : ∀ x y, Kq x y → Kp x y)
    (par0 ht0 : Nat → Nat)
    (c1 : ∀ z, 3 ≤ z → z < n →
      par0 z < n ∧ IntEdge mem T z (par0 z) ∧ ¬ Kq z (par0 z) ∧ ht0 (par0 z) < ht0 z)
    (c2 : ∀ x y, IntEdge mem T x y → ¬ Kq x y →
      (3 ≤ x ∧ x < n ∧ par0 x = y) ∨ (3 ≤ y ∧ y < n ∧ par0 y = x))
    (Sx : Nat → Prop) (r : Nat)
    (hB : ∀ z, Sx z → 3 ≤ z ∧ (z = a ∨ z = b ∨ z = c) ∧ Kp z (par0 z) ∧ ht0 r < ht0 z)
    (hC : (r = a ∨ r = b ∨ r = c) ∧ ¬ Sx r)
    (hD : ∀ z, ¬ Sx z → 3 ≤ z → z < n → ¬ Kq z (par0 z) → ¬ Kp z (par0 z))
    (hE : ∀ y, (y = a ∨ y = b ∨ y = c) → (¬ Kp n y ↔ (y = r ∨ Sx y))) :
    RimRes mem (n + 1) Kp T' := by
  have ha := H.2.2.2.2.2.1; have hb := H.2.2.2.2.2.2.1; have hc := H.2.2.2.2.2.2.2.1
  have hn3 := H.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨newPar n r Sx par0, newHt n r ht0, ?_, ?_⟩
  · intro z hz3 hzn
    by_cases e : z = n
    · subst e
      have hrn : r ≠ z := by rcases hC.1 with h | h | h <;> omega
      rw [newPar_n, newHt_n, newHt_o hrn]
      refine ⟨by rcases hC.1 with h | h | h <;> omega, (sg_ie_new H r).2 hC.1,
        (hE r hC.1).2 (Or.inl rfl), by omega⟩
    · by_cases hs : Sx z
      · obtain ⟨_, hzabc, _, hht⟩ := hB z hs
        rw [newPar_S e hs, newHt_n, newHt_o e]
        exact ⟨by omega, ie_symm ((sg_ie_new H z).2 hzabc),
          fun hk' => (hE z hzabc).2 (Or.inr hs) (hS _ _ hk'), by omega⟩
      · have hzn2 : z < n := by omega
        obtain ⟨p1, p2, p3, p4⟩ := c1 z hz3 hzn2
        have hpn : par0 z ≠ n := by omega
        rw [newPar_o e hs, newHt_o e, newHt_o hpn]
        exact ⟨by omega, (sg_ie_old H z (par0 z) e hpn).2 p2, hD z hs hz3 hzn2 p3, by omega⟩
  · have key : ∀ y, IntEdge mem T' n y → ¬ Kp n y →
        (3 ≤ n ∧ n < n + 1 ∧ newPar n r Sx par0 n = y) ∨
          (3 ≤ y ∧ y < n + 1 ∧ newPar n r Sx par0 y = n) := by
      intro y hie hk
      have hy := (sg_ie_new H y).1 hie
      have hyn : y ≠ n := by rcases hy with h | h | h <;> omega
      rcases (hE y hy).1 hk with e | hs
      · exact Or.inl ⟨hn3, by omega, by rw [newPar_n, e]⟩
      · exact Or.inr ⟨(hB y hs).1, by omega, newPar_S hyn hs⟩
    intro x y hie hk
    by_cases hx : x = n
    · subst hx; exact key y hie hk
    · by_cases hy : y = n
      · subst hy; exact (key x (ie_symm hie) (fun h => hk (hS _ _ h))).symm
      · rcases c2 x y ((sg_ie_old H x y hx hy).1 hie) (fun h => hk (hKq _ _ h)) with
          ⟨h3, hlt, hp⟩ | ⟨h3, hlt, hp⟩
        · by_cases hs : Sx x
          · exact absurd (hp ▸ (hB x hs).2.2.1) hk
          · exact Or.inl ⟨h3, by omega, by rw [newPar_o hx hs, hp]⟩
        · by_cases hs : Sx y
          · exact absurd (hS _ _ (hp ▸ (hB y hs).2.2.1)) hk
          · exact Or.inr ⟨h3, by omega, by rw [newPar_o hy hs, hp]⟩

omit H in
theorem sg_delE_n {Kp : Nat → Nat → Prop} {u v x : Nat} (hu : u < n) (hv : v < n) (hk : Kp n x) :
    delE Kp u v n x := ⟨hk, fun h => by omega, fun h => by omega⟩

/-- A new face whose two spokes are cut is a leaf through its third edge `{p,q}`. -/
theorem sg_leaf_adj {Kp : Nat → Nat → Prop} (hS : Symm Kp) (T1 : α → Prop) (hT1 : ∀ g, T1 g → T' g)
    (fl : α) (p q : Nat) (hm : ∀ u, mem fl u ↔ u = n ∨ u = p ∨ u = q)
    (kp : ¬ Kp n p) (kq : ¬ Kp n q)
    (hnot : ∀ i, (i = f1 ∨ i = f2 ∨ i = f3) → i ≠ fl → ¬ (mem i p ∧ mem i q))
    {g : α} (ha : Adj mem Kp T1 fl g) : T g ∧ g ≠ f ∧ mem g p ∧ mem g q ∧ Kp p q := by
  obtain ⟨_, hg, hne, x, y, hxy, h1, h2, h3, h4, hk⟩ := ha
  have ex := (hm x).1 h1; have ey := (hm y).1 h2
  have hpq : mem g p ∧ mem g q ∧ Kp p q := by
    rcases ex with rfl | rfl | rfl <;> rcases ey with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | exact absurd hk kp
      | exact absurd hk kq
      | exact absurd (hS _ _ hk) kp
      | exact absurd (hS _ _ hk) kq
      | exact ⟨h3, h4, hk⟩
      | exact ⟨h4, h3, hS _ _ hk⟩
  rcases (sg_T' H g).1 (hT1 g hg) with hg' | hg'
  · exact ⟨hg'.1, hg'.2, hpq⟩
  · exact absurd ⟨hpq.1, hpq.2.1⟩ (hnot g hg' (fun e => hne e.symm))

/-- Three kept spokes form a cycle. -/
theorem sg_no_three {Kp : Nat → Nat → Prop} (hF : Forest mem Kp T') (ka : Kp n a) (kb : Kp n b)
    (kc : Kp n c) : False := by
  have hab := H.2.2.2.2.2.2.2.2.1; have hbc := H.2.2.2.2.2.2.2.2.2.1
  have hca := H.2.2.2.2.2.2.2.2.2.2.1
  have ha := H.2.2.2.2.2.1; have hb := H.2.2.2.2.2.2.1; have hc := H.2.2.2.2.2.2.2.1
  have F1 := sg_f1 H; have F2 := sg_f2 H; have F3 := sg_f3 H; have NE := sg_ne H
  have TN := sg_T'new H
  apply hF f3 f1 n a TN.2.2 TN.1 (fun e => NE.2.2 e.symm) (by omega) F3.1 F3.2.2.1 F1.1 F1.2.1 ka
  refine Reach.tail (Reach.tail (Reach.refl f3) ⟨TN.2.2, TN.2.1, fun e => NE.2.1 e.symm, n, c,
    by omega, F3.1, F3.2.1, F2.1, F2.2.2.1, kc, fun h => by omega, fun h => by omega⟩)
    ⟨TN.2.1, TN.1, fun e => NE.1 e.symm, n, b, by omega, F2.1, F2.2.1, F1.1, F1.2.2.1, kb,
      fun h => by omega, fun h => by omega⟩

/-- Two kept spokes `na`, `nb`: contract. -/
theorem sg_two (hC : Claim mem n T) {Kp : Nat → Nat → Prop} (hS : Symm Kp) (hc : Conn mem Kp T')
    (hF : Forest mem Kp T') (ka : Kp n a) (kb : Kp n b) (kc : ¬ Kp n c) : RimRes mem (n + 1) Kp T' := by
  have hab := H.2.2.2.2.2.2.2.2.1; have hbc := H.2.2.2.2.2.2.2.2.2.1
  have hca := H.2.2.2.2.2.2.2.2.2.2.1
  have ha := H.2.2.2.2.2.1; have hb := H.2.2.2.2.2.2.1; have hc' := H.2.2.2.2.2.2.2.1
  have F1 := sg_f1 H; have F2 := sg_f2 H; have F3 := sg_f3 H; have NE := sg_ne H
  have TN := sg_T'new H
  have Cn : Conn mem Kp T :=
    sg_conn_down H T' (fun _ h => h) (fun _ _ _ _ _ _ _ _ _ _ _ _ hk _ => hk) (fun g h hg hh => hc g h hg hh)
      TN.1 (fun g hg hgf => sg_T'old H g hg hgf)
  have hJ : ∀ u v, u < n → v < n → ∀ i k, (i = f1 ∨ i = f2 ∨ i = f3) → (k = f1 ∨ k = f2 ∨ k = f3) →
      Reach mem (delE Kp u v) T' i k := by
    intro u v hu hv i k hi hk
    have a13 : Adj mem (delE Kp u v) T' f1 f3 :=
      ⟨TN.1, TN.2.2, NE.2.2, n, a, by omega, F1.1, F1.2.1, F3.1, F3.2.2.1, sg_delE_n hu hv ka⟩
    have a12 : Adj mem (delE Kp u v) T' f1 f2 :=
      ⟨TN.1, TN.2.1, NE.1, n, b, by omega, F1.1, F1.2.2.1, F2.1, F2.2.1, sg_delE_n hu hv kb⟩
    have r1 : ∀ j, (j = f1 ∨ j = f2 ∨ j = f3) → Reach mem (delE Kp u v) T' f1 j := by
      rintro j (rfl | rfl | rfl)
      · exact Reach.refl _
      · exact reach_single a12
      · exact reach_single a13
    exact reach_trans (reach_symm (r1 i hi)) (r1 k hk)
  have Fo : Forest mem Kp T :=
    sg_forest_down H (fun _ _ h => h) (fun i => i = f1 ∨ i = f2 ∨ i = f3) (fun _ h => h)
      ⟨f1, Or.inl rfl⟩ hJ (fun x y hxy hx hy _ => sg_cover H x y hxy hx hy) hF
  obtain ⟨par0, ht0, c1, c2⟩ := hC Kp hS Cn Fo
  refine sg_recomb H hS (fun _ _ h => h) par0 ht0 c1 c2 (fun _ => False) c (fun _ h => h.elim)
    ⟨Or.inr (Or.inr rfl), id⟩ (fun _ _ _ _ h => h) ?_
  intro y hy
  rcases hy with rfl | rfl | rfl
  · exact ⟨fun h => absurd ka h, fun h => h.elim (fun e => absurd e (by omega)) False.elim⟩
  · exact ⟨fun h => absurd kb h, fun h => h.elim (fun e => absurd e (by omega)) False.elim⟩
  · exact ⟨fun _ => Or.inl rfl, fun _ => kc⟩


/-- One kept spoke `nb`: delete the leaf `f3`, contract, and re-route the cut edge `{c,a}` through
`n`. -/
theorem sg_one (hC : Claim mem n T) {Kp : Nat → Nat → Prop} (hS : Symm Kp) (hc : Conn mem Kp T')
    (hF : Forest mem Kp T') (ka : ¬ Kp n a) (kb : Kp n b) (kc : ¬ Kp n c) :
    RimRes mem (n + 1) Kp T' := by
  have hab := H.2.2.2.2.2.2.2.2.1; have hbc := H.2.2.2.2.2.2.2.2.2.1
  have hca := H.2.2.2.2.2.2.2.2.2.2.1
  have ha := H.2.2.2.2.2.1; have hb := H.2.2.2.2.2.2.1; have hc' := H.2.2.2.2.2.2.2.1
  have hM := H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have F1 := sg_f1 H; have F2 := sg_f2 H; have NE := sg_ne H
  have TN := sg_T'new H; have FM := sg_fmem H; have hTf := sg_Tf H
  have hnot3 : ∀ i, (i = f1 ∨ i = f2 ∨ i = f3) → i ≠ f3 → ¬ (mem i c ∧ mem i a) := by
    rintro i (e | e | e) hi ⟨h1, h2⟩
    · rw [e] at h1; exact F1.2.2.2 h1
    · rw [e] at h2; exact F2.2.2.2 h2
    · exact hi e
  have L3 : ∀ (T1 : α → Prop), (∀ g, T1 g → T' g) → ∀ g, Adj mem Kp T1 f3 g →
      T g ∧ g ≠ f ∧ mem g c ∧ mem g a ∧ Kp c a :=
    fun T1 hT1 g hg => sg_leaf_adj H hS T1 hT1 f3 c a H.2.2.2.1 kc ka hnot3 hg
  obtain ⟨h0, hh0⟩ : ∃ g, Adj mem Kp T' f3 g := by
    rcases reach_head (hc f3 f1 TN.2.2 TN.1) with e | ⟨g, hg, _⟩
    · exact absurd e.symm NE.2.2
    · exact ⟨g, hg⟩
  obtain ⟨hT0, h0f, h0c, h0a, kca⟩ := L3 T' (fun _ h => h) h0 hh0
  have hIE : IntEdge mem T c a := ⟨hca, f, h0, hTf, hT0, fun e => h0f e.symm, FM.2.2, FM.1, h0c, h0a⟩
  have uniq : ∀ h h', Adj mem Kp T' f3 h → Adj mem Kp T' f3 h' → h = h' := by
    intro h h' ah ah'
    obtain ⟨t1, n1, c1', a1', _⟩ := L3 T' (fun _ h => h) h ah
    obtain ⟨t2, n2, c2', a2', _⟩ := L3 T' (fun _ h => h) h' ah'
    rcases hM c a h h' f hca t1 t2 hTf c1' a1' c2' a2' FM.2.2 FM.1 with e | e | e
    · exact e
    · exact absurd e n2
    · exact absurd e n1
  have R1 : ∀ g h, (T' g ∧ g ≠ f3) → (T' h ∧ h ≠ f3) →
      Reach mem Kp (fun g => T' g ∧ g ≠ f3) g h :=
    fun g h hg hh => (reach_leaf f3 uniq (hc g h hg.1 hh.1) hg.2).1 hh.2
  have oldca : ∀ g, (T' g ∧ g ≠ f3) → mem g c → mem g a → T g ∧ g ≠ f := by
    intro g hg gc ga
    rcases (sg_T' H g).1 hg.1 with h | h | h | h
    · exact h
    · rw [h] at gc; exact absurd gc F1.2.2.2
    · rw [h] at ga; exact absurd ga F2.2.2.2
    · exact absurd h hg.2
  have hK : ∀ g h x y, (T' g ∧ g ≠ f3) → (T' h ∧ h ≠ f3) → g ≠ h → x ≠ y → mem g x → mem g y →
      mem h x → mem h y → Kp x y → phiS f f1 f2 f3 g ≠ phiS f f1 f2 f3 h → delE Kp c a x y := by
    intro g h x y hg hh hgh _ gx gy hx hy hk _
    have no : ¬ (mem g c ∧ mem g a ∧ mem h c ∧ mem h a) := by
      rintro ⟨gc, ga, hc2, ha2⟩
      obtain ⟨tg, gf⟩ := oldca g hg gc ga
      obtain ⟨th, hf⟩ := oldca h hh hc2 ha2
      rcases hM c a g h f hca tg th hTf gc ga hc2 ha2 FM.2.2 FM.1 with e | e | e
      · exact hgh e
      · exact hf e
      · exact gf e
    refine ⟨hk, fun ⟨e1, e2⟩ => ?_, fun ⟨e1, e2⟩ => ?_⟩
    · exact no ⟨e1 ▸ gx, e2 ▸ gy, e1 ▸ hx, e2 ▸ hy⟩
    · exact no ⟨e2 ▸ gy, e1 ▸ gx, e2 ▸ hy, e1 ▸ hx⟩
  have Cn : Conn mem (delE Kp c a) T :=
    sg_conn_down H (fun g => T' g ∧ g ≠ f3) (fun _ h => h.1) hK R1 ⟨TN.1, NE.2.2⟩
      (fun g hg hgf => ⟨sg_T'old H g hg hgf, (sg_old_ne H g hg).2.2⟩)
  have hJ : ∀ u v, u < n → v < n → ∀ i k, (i = f1 ∨ i = f2) → (k = f1 ∨ k = f2) →
      Reach mem (delE Kp u v) T' i k := by
    intro u v hu hv i k hi hk
    have a12 : Adj mem (delE Kp u v) T' f1 f2 :=
      ⟨TN.1, TN.2.1, NE.1, n, b, by omega, F1.1, F1.2.2.1, F2.1, F2.2.1, sg_delE_n hu hv kb⟩
    rcases hi with rfl | rfl <;> rcases hk with rfl | rfl
    · exact Reach.refl _
    · exact reach_single a12
    · exact reach_single (adj_symm a12)
    · exact Reach.refl _
  have hcov : ∀ x y, x ≠ y → mem f x → mem f y → delE Kp c a x y →
      ∃ i, (i = f1 ∨ i = f2) ∧ mem i x ∧ mem i y := by
    intro x y hxy hx hy hk
    obtain ⟨i, hi, ix, iy⟩ := sg_cover H x y hxy hx hy
    rcases hi with e | e | e
    · exact ⟨i, Or.inl e, ix, iy⟩
    · exact ⟨i, Or.inr e, ix, iy⟩
    · exfalso
      rw [e] at ix iy
      have ex := (H.1 x).1 hx; have ey := (H.1 y).1 hy
      have ex3 := (H.2.2.2.1 x).1 ix; have ey3 := (H.2.2.2.1 y).1 iy
      have : (x = c ∧ y = a) ∨ (x = a ∧ y = c) := by omega
      rcases this with h | h
      · exact hk.2.1 h
      · exact hk.2.2 h
  have Fo : Forest mem (delE Kp c a) T :=
    sg_forest_down H (fun x y h => h.1) (fun i => i = f1 ∨ i = f2)
      (fun i h => h.elim Or.inl (fun e => Or.inr (Or.inl e))) ⟨f1, Or.inl rfl⟩ hJ hcov hF
  obtain ⟨par0, ht0, c1, c2⟩ := hC _ (delE_symm hS c a) Cn Fo
  rcases c2 c a hIE (fun h => h.2.1 ⟨rfl, rfl⟩) with ⟨h3c, hcn, hpc⟩ | ⟨h3a, han, hpa⟩
  · have qc := (c1 c h3c hcn).2.2.2
    rw [hpc] at qc
    refine sg_recomb H hS (fun x y h => h.1) par0 ht0 c1 c2 (fun z => z = c) a ?_
      ⟨Or.inl rfl, fun e => hca e.symm⟩ ?_ ?_
    · intro z hz
      rw [hz, hpc]
      exact ⟨h3c, Or.inr (Or.inr rfl), kca, qc⟩
    · intro z hz hz3 hzn hnq hk
      apply hnq
      refine ⟨hk, fun h => hz h.1, fun ⟨e1, e2⟩ => ?_⟩
      have q1 := (c1 z hz3 hzn).2.2.2
      rw [e2, e1] at q1
      omega
    · intro y hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨fun _ => Or.inl rfl, fun _ => ka⟩
      · exact ⟨fun h => absurd kb h, fun h => h.elim (fun e => absurd e (by omega))
          (fun e => absurd (show y = c from e) (by omega))⟩
      · exact ⟨fun _ => Or.inr rfl, fun _ => kc⟩
  · have qa := (c1 a h3a han).2.2.2
    rw [hpa] at qa
    refine sg_recomb H hS (fun x y h => h.1) par0 ht0 c1 c2 (fun z => z = a) c ?_
      ⟨Or.inr (Or.inr rfl), hca⟩ ?_ ?_
    · intro z hz
      rw [hz, hpa]
      exact ⟨h3a, Or.inl rfl, hS _ _ kca, qa⟩
    · intro z hz hz3 hzn hnq hk
      apply hnq
      refine ⟨hk, fun ⟨e1, e2⟩ => ?_, fun h => hz h.1⟩
      have q1 := (c1 z hz3 hzn).2.2.2
      rw [e2, e1] at q1
      omega
    · intro y hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨fun _ => Or.inr rfl, fun _ => ka⟩
      · exact ⟨fun h => absurd kb h, fun h => h.elim (fun e => absurd e (by omega))
          (fun e => absurd (show y = a from e) (by omega))⟩
      · exact ⟨fun _ => Or.inl rfl, fun _ => kc⟩


/-- No kept spoke: delete the leaves `f3`, `f2`, contract, and replace the two cut edges
`{b,c}`, `{c,a}` by a star at `n`. -/
theorem sg_zero (hC : Claim mem n T) {Kp : Nat → Nat → Prop} (hS : Symm Kp) (hc : Conn mem Kp T')
    (hF : Forest mem Kp T') (ka : ¬ Kp n a) (kb : ¬ Kp n b) (kc : ¬ Kp n c) :
    RimRes mem (n + 1) Kp T' := by
  have hab := H.2.2.2.2.2.2.2.2.1; have hbc := H.2.2.2.2.2.2.2.2.2.1
  have hca := H.2.2.2.2.2.2.2.2.2.2.1
  have ha := H.2.2.2.2.2.1; have hb := H.2.2.2.2.2.2.1; have hc' := H.2.2.2.2.2.2.2.1
  have hM := H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have F1 := sg_f1 H; have F2 := sg_f2 H; have F3 := sg_f3 H; have NE := sg_ne H
  have TN := sg_T'new H; have FM := sg_fmem H; have hTf := sg_Tf H
  have hnot3 : ∀ i, (i = f1 ∨ i = f2 ∨ i = f3) → i ≠ f3 → ¬ (mem i c ∧ mem i a) := by
    rintro i (e | e | e) hi ⟨h1, h2⟩
    · rw [e] at h1; exact F1.2.2.2 h1
    · rw [e] at h2; exact F2.2.2.2 h2
    · exact hi e
  have hnot2 : ∀ i, (i = f1 ∨ i = f2 ∨ i = f3) → i ≠ f2 → ¬ (mem i b ∧ mem i c) := by
    rintro i (e | e | e) hi ⟨h1, h2⟩
    · rw [e] at h2; exact F1.2.2.2 h2
    · exact hi e
    · rw [e] at h1; exact F3.2.2.2 h1
  have L3 : ∀ (T1 : α → Prop), (∀ g, T1 g → T' g) → ∀ g, Adj mem Kp T1 f3 g →
      T g ∧ g ≠ f ∧ mem g c ∧ mem g a ∧ Kp c a :=
    fun T1 hT1 g hg => sg_leaf_adj H hS T1 hT1 f3 c a H.2.2.2.1 kc ka hnot3 hg
  have L2 : ∀ (T1 : α → Prop), (∀ g, T1 g → T' g) → ∀ g, Adj mem Kp T1 f2 g →
      T g ∧ g ≠ f ∧ mem g b ∧ mem g c ∧ Kp b c :=
    fun T1 hT1 g hg => sg_leaf_adj H hS T1 hT1 f2 b c H.2.2.1 kb kc hnot2 hg
  obtain ⟨h3', hh3'⟩ : ∃ g, Adj mem Kp T' f3 g := by
    rcases reach_head (hc f3 f1 TN.2.2 TN.1) with e | ⟨g, hg, _⟩
    · exact absurd e.symm NE.2.2
    · exact ⟨g, hg⟩
  obtain ⟨h2', hh2'⟩ : ∃ g, Adj mem Kp T' f2 g := by
    rcases reach_head (hc f2 f1 TN.2.1 TN.1) with e | ⟨g, hg, _⟩
    · exact absurd e.symm NE.1
    · exact ⟨g, hg⟩
  obtain ⟨t3, n3, c3, a3, kca⟩ := L3 T' (fun _ h => h) h3' hh3'
  obtain ⟨t2, n2, b2, c2', kbc⟩ := L2 T' (fun _ h => h) h2' hh2'
  have hIEca : IntEdge mem T c a := ⟨hca, f, h3', hTf, t3, fun e => n3 e.symm, FM.2.2, FM.1, c3, a3⟩
  have hIEbc : IntEdge mem T b c := ⟨hbc, f, h2', hTf, t2, fun e => n2 e.symm, FM.2.1, FM.2.2, b2, c2'⟩
  have uniq3 : ∀ h h', Adj mem Kp T' f3 h → Adj mem Kp T' f3 h' → h = h' := by
    intro h h' ah ah'
    obtain ⟨t1, n1, c1', a1', _⟩ := L3 T' (fun _ h => h) h ah
    obtain ⟨t2, n2, c2', a2', _⟩ := L3 T' (fun _ h => h) h' ah'
    rcases hM c a h h' f hca t1 t2 hTf c1' a1' c2' a2' FM.2.2 FM.1 with e | e | e
    · exact e
    · exact absurd e n2
    · exact absurd e n1
  have uniq2 : ∀ h h', Adj mem Kp (fun g => T' g ∧ g ≠ f3) f2 h →
      Adj mem Kp (fun g => T' g ∧ g ≠ f3) f2 h' → h = h' := by
    intro h h' ah ah'
    obtain ⟨t1, n1, b1, c1', _⟩ := L2 _ (fun _ h => h.1) h ah
    obtain ⟨t2, n2, b2, c2', _⟩ := L2 _ (fun _ h => h.1) h' ah'
    rcases hM b c h h' f hbc t1 t2 hTf b1 c1' b2 c2' FM.2.1 FM.2.2 with e | e | e
    · exact e
    · exact absurd e n2
    · exact absurd e n1
  have R2 : ∀ g h, ((T' g ∧ g ≠ f3) ∧ g ≠ f2) → ((T' h ∧ h ≠ f3) ∧ h ≠ f2) →
      Reach mem Kp (fun g => (T' g ∧ g ≠ f3) ∧ g ≠ f2) g h := by
    intro g h hg hh
    have r1 := (reach_leaf f3 uniq3 (hc g h hg.1.1 hh.1.1) hg.1.2).1 hh.1.2
    exact (reach_leaf (T := fun g => T' g ∧ g ≠ f3) f2 uniq2 r1 hg.2).1 hh.2
  have old2 : ∀ g, ((T' g ∧ g ≠ f3) ∧ g ≠ f2) → mem g c → T g ∧ g ≠ f := by
    intro g hg gc
    rcases (sg_T' H g).1 hg.1.1 with h | h | h | h
    · exact h
    · rw [h] at gc; exact absurd gc F1.2.2.2
    · exact absurd h hg.2
    · exact absurd h hg.1.2
  have hK : ∀ g h x y, ((T' g ∧ g ≠ f3) ∧ g ≠ f2) → ((T' h ∧ h ≠ f3) ∧ h ≠ f2) → g ≠ h → x ≠ y →
      mem g x → mem g y → mem h x → mem h y → Kp x y → phiS f f1 f2 f3 g ≠ phiS f f1 f2 f3 h →
      delE (delE Kp b c) c a x y := by
    intro g h x y hg hh hgh _ gx gy hx hy hk _
    have no : ∀ p, (p = a ∨ p = b) → ¬ (mem g c ∧ mem g p ∧ mem h c ∧ mem h p) := by
      rintro p hp ⟨gc, gp, hc2, hp2⟩
      obtain ⟨tg, gf⟩ := old2 g hg gc
      obtain ⟨th, hf⟩ := old2 h hh hc2
      have fp : mem f p := by
        rcases hp with e | e
        · rw [e]; exact FM.1
        · rw [e]; exact FM.2.1
      have hcp : c ≠ p := by rcases hp with e | e <;> omega
      rcases hM c p g h f hcp tg th hTf gc gp hc2 hp2 FM.2.2 fp with e | e | e
      · exact hgh e
      · exact hf e
      · exact gf e
    refine ⟨⟨hk, fun ⟨e1, e2⟩ => ?_, fun ⟨e1, e2⟩ => ?_⟩, fun ⟨e1, e2⟩ => ?_, fun ⟨e1, e2⟩ => ?_⟩
    · exact no b (Or.inr rfl) ⟨e2 ▸ gy, e1 ▸ gx, e2 ▸ hy, e1 ▸ hx⟩
    · exact no b (Or.inr rfl) ⟨e1 ▸ gx, e2 ▸ gy, e1 ▸ hx, e2 ▸ hy⟩
    · exact no a (Or.inl rfl) ⟨e1 ▸ gx, e2 ▸ gy, e1 ▸ hx, e2 ▸ hy⟩
    · exact no a (Or.inl rfl) ⟨e2 ▸ gy, e1 ▸ gx, e2 ▸ hy, e1 ▸ hx⟩
  have Cn : Conn mem (delE (delE Kp b c) c a) T :=
    sg_conn_down H (fun g => (T' g ∧ g ≠ f3) ∧ g ≠ f2) (fun _ h => h.1.1) hK R2 ⟨⟨TN.1, NE.2.2⟩, NE.1⟩
      (fun g hg hgf => ⟨⟨sg_T'old H g hg hgf, (sg_old_ne H g hg).2.2⟩, (sg_old_ne H g hg).2.1⟩)
  have hcov : ∀ x y, x ≠ y → mem f x → mem f y → delE (delE Kp b c) c a x y →
      ∃ i, i = f1 ∧ mem i x ∧ mem i y := by
    intro x y hxy hx hy hk
    obtain ⟨i, hi, ix, iy⟩ := sg_cover H x y hxy hx hy
    have ex := (H.1 x).1 hx; have ey := (H.1 y).1 hy
    rcases hi with e | e | e
    · exact ⟨i, e, ix, iy⟩
    · exfalso
      rw [e] at ix iy
      have ex2 := (H.2.2.1 x).1 ix; have ey2 := (H.2.2.1 y).1 iy
      have : (x = b ∧ y = c) ∨ (x = c ∧ y = b) := by omega
      rcases this with h | h
      · exact hk.1.2.1 h
      · exact hk.1.2.2 h
    · exfalso
      rw [e] at ix iy
      have ex3 := (H.2.2.2.1 x).1 ix; have ey3 := (H.2.2.2.1 y).1 iy
      have : (x = c ∧ y = a) ∨ (x = a ∧ y = c) := by omega
      rcases this with h | h
      · exact hk.2.1 h
      · exact hk.2.2 h
  have Fo : Forest mem (delE (delE Kp b c) c a) T :=
    sg_forest_down H (fun x y h => h.1.1) (fun i => i = f1) (fun i h => Or.inl h) ⟨f1, rfl⟩
      (fun _ _ _ _ i k hi hk => by rw [hi, hk]; exact Reach.refl _) hcov hF
  obtain ⟨par0, ht0, c1, c2⟩ := hC _ (delE_symm (delE_symm hS b c) c a) Cn Fo
  have cyc : ∀ z w, 3 ≤ z → z < n → 3 ≤ w → w < n → par0 z = w → par0 w = z → False := by
    intro z w h1 h2 h3 h4 e1 e2
    have q1 := (c1 z h1 h2).2.2.2; have q2 := (c1 w h3 h4).2.2.2
    rw [e1] at q1; rw [e2] at q2; omega
  have hEall : ∀ (r : Nat) (Sx : Nat → Prop), (∀ y, (y = a ∨ y = b ∨ y = c) → (y = r ∨ Sx y)) →
      ∀ y, (y = a ∨ y = b ∨ y = c) → (¬ Kp n y ↔ (y = r ∨ Sx y)) := by
    intro r Sx hcv y hy
    refine ⟨fun _ => hcv y hy, fun _ => ?_⟩
    rcases hy with e | e | e <;> rw [e]
    · exact ka
    · exact kb
    · exact kc
  have nbc : ¬ delE (delE Kp b c) c a b c := fun h => h.1.2.1 ⟨rfl, rfl⟩
  have nca : ¬ delE (delE Kp b c) c a c a := fun h => h.2.1 ⟨rfl, rfl⟩
  rcases c2 b c hIEbc nbc with ⟨h3b, hbn, pb⟩ | ⟨h3c, hcn, pc⟩ <;>
    rcases c2 c a hIEca nca with ⟨h3c', hcn', pc'⟩ | ⟨h3a, han, pa⟩
  · -- `b → c → a`: star at `n` with root `a`
    have qb := (c1 b h3b hbn).2.2.2; rw [pb] at qb
    have qc := (c1 c h3c' hcn').2.2.2; rw [pc'] at qc
    refine sg_recomb H hS (fun x y h => h.1.1) par0 ht0 c1 c2 (fun z => z = b ∨ z = c) a ?_
      ⟨Or.inl rfl, fun h => by rcases h with h | h <;> omega⟩ ?_
      (hEall a _ (fun y hy => by rcases hy with h | h | h <;> simp [h]))
    · intro z hz
      rcases hz with e | e <;> rw [e]
      · rw [pb]; exact ⟨h3b, Or.inr (Or.inl rfl), kbc, by omega⟩
      · rw [pc']; exact ⟨h3c', Or.inr (Or.inr rfl), kca, qc⟩
    · intro z hz hz3 hzn hnq hk
      apply hnq
      refine ⟨⟨hk, fun h => hz (Or.inl h.1), fun h => hz (Or.inr h.1)⟩, fun h => hz (Or.inr h.1),
        fun ⟨e1, e2⟩ => ?_⟩
      rw [e1] at e2 hz3 hzn
      exact cyc a c hz3 hzn h3c' hcn' e2 pc'
  · -- `b → c ← a`: star at `n` with root `c`
    have qb := (c1 b h3b hbn).2.2.2; rw [pb] at qb
    have qa := (c1 a h3a han).2.2.2; rw [pa] at qa
    refine sg_recomb H hS (fun x y h => h.1.1) par0 ht0 c1 c2 (fun z => z = b ∨ z = a) c ?_
      ⟨Or.inr (Or.inr rfl), fun h => by rcases h with h | h <;> omega⟩ ?_
      (hEall c _ (fun y hy => by rcases hy with h | h | h <;> simp [h]))
    · intro z hz
      rcases hz with e | e <;> rw [e]
      · rw [pb]; exact ⟨h3b, Or.inr (Or.inl rfl), kbc, qb⟩
      · rw [pa]; exact ⟨h3a, Or.inl rfl, hS _ _ kca, qa⟩
    · intro z hz hz3 hzn hnq hk
      apply hnq
      refine ⟨⟨hk, fun h => hz (Or.inl h.1), fun ⟨e1, e2⟩ => ?_⟩, fun ⟨e1, e2⟩ => ?_,
        fun h => hz (Or.inr h.1)⟩
      · rw [e1] at e2 hz3 hzn
        exact cyc c b hz3 hzn h3b hbn e2 pb
      · rw [e1] at e2 hz3 hzn
        exact cyc c a hz3 hzn h3a han e2 pa
  · exact absurd (pc'.symm.trans pc) hab
  · -- `a → c → b`: star at `n` with root `b`
    have qc := (c1 c h3c hcn).2.2.2; rw [pc] at qc
    have qa := (c1 a h3a han).2.2.2; rw [pa] at qa
    refine sg_recomb H hS (fun x y h => h.1.1) par0 ht0 c1 c2 (fun z => z = c ∨ z = a) b ?_
      ⟨Or.inr (Or.inl rfl), fun h => by rcases h with h | h <;> omega⟩ ?_
      (hEall b _ (fun y hy => by rcases hy with h | h | h <;> simp [h]))
    · intro z hz
      rcases hz with e | e <;> rw [e]
      · rw [pc]; exact ⟨h3c, Or.inr (Or.inr rfl), hS _ _ kbc, qc⟩
      · rw [pa]; exact ⟨h3a, Or.inl rfl, hS _ _ kca, by omega⟩
    · intro z hz hz3 hzn hnq hk
      apply hnq
      refine ⟨⟨hk, fun ⟨e1, e2⟩ => ?_, fun h => hz (Or.inl h.1)⟩, fun h => hz (Or.inl h.1),
        fun h => hz (Or.inr h.1)⟩
      rw [e1] at e2 hz3 hzn
      exact cyc b c hz3 hzn h3c hcn e2 pc

end Cases

/-- **One stacking step preserves `Claim`.** -/
theorem step_claim (H : StepGeom mem T T' f f1 f2 f3 a b c n) (hC : Claim mem n T) :
    Claim mem (n + 1) T' := by
  intro Kp hS hc hF
  by_cases ka : Kp n a <;> by_cases kb : Kp n b <;> by_cases kc : Kp n c
  · exact (sg_no_three H hF ka kb kc).elim
  · exact sg_two H hC hS hc hF ka kb kc
  · exact sg_two H.rot.rot hC hS hc hF kc ka kb
  · exact sg_one H.rot.rot hC hS hc hF kc ka kb
  · exact sg_two H.rot hC hS hc hF kb kc ka
  · exact sg_one H hC hS hc hF ka kb kc
  · exact sg_one H.rot hC hS hc hF kb kc ka
  · exact sg_zero H hC hS hc hF ka kb kc

end Step

/-! ## The single face, and transfer along a relabelling -/

section Base
variable {α : Type} {mem : α → Nat → Prop}

theorem base_good (f0 : α) (h0 : ∀ u, mem f0 u ↔ u = 0 ∨ u = 1 ∨ u = 2) (T0 : α → Prop)
    (hT0 : ∀ g, T0 g ↔ g = f0) : Good mem 3 T0 := by
  refine ⟨fun g u hg hu => ?_, fun g h hg hh _ => ?_, fun _ _ g h _ _ hg hh _ _ _ _ _ _ _ => ?_⟩
  · rw [(hT0 g).1 hg] at hu; have := (h0 u).1 hu; omega
  · rw [(hT0 g).1 hg, (hT0 h).1 hh]
  · exact Or.inl ((hT0 g).1 hg ▸ ((hT0 h).1 hh).symm)

theorem base_claim (f0 : α) (T0 : α → Prop) (hT0 : ∀ g, T0 g ↔ g = f0) : Claim mem 3 T0 := by
  intro Kp _ _ _
  refine ⟨id, id, fun z h1 h2 => absurd h2 (by omega), fun x y hie _ => ?_⟩
  obtain ⟨_, g, h, hg, hh, hgh, _⟩ := hie
  exact absurd (((hT0 g).1 hg).trans ((hT0 h).1 hh).symm) hgh

end Base

section Transfer
variable {α β : Type} {mem : α → Nat → Prop} {mem' : β → Nat → Prop}

/-- `s` is the face `t` relabelled by `σ`. -/
def Corr (mem : α → Nat → Prop) (mem' : β → Nat → Prop) (σ : Nat → Nat) (t : α) (s : β) : Prop :=
  ∀ w, mem' s w ↔ ∃ u, mem t u ∧ σ u = w

/-- Hypotheses of a relabelling: `σ` injective on the vertices, faces correspond both ways, faces
of `U` determined by their vertex sets. -/
def Relabel (mem : α → Nat → Prop) (mem' : β → Nat → Prop) (n : Nat) (σ : Nat → Nat)
    (T : α → Prop) (U : β → Prop) : Prop :=
  (∀ u v, u < n → v < n → σ u = σ v → u = v) ∧
  (∀ t, T t → ∃ s, U s ∧ Corr mem mem' σ t s) ∧ (∀ s, U s → ∃ t, T t ∧ Corr mem mem' σ t s) ∧
  (∀ s s', U s → U s' → (∀ w, mem' s w ↔ mem' s' w) → s = s')

variable {n : Nat} {σ : Nat → Nat} {T : α → Prop} {U : β → Prop}

theorem corr_mem {t : α} {s : β} (hc : Corr mem mem' σ t s) {u : Nat} (hu : mem t u) : mem' s (σ u) :=
  (hc (σ u)).2 ⟨u, hu, rfl⟩

theorem corr_back (hG : Good mem n T) (hR : Relabel mem mem' n σ T U) {t : α} (ht : T t) {s : β}
    (hc : Corr mem mem' σ t s) {u : Nat} (hu : u < n) (hs : mem' s (σ u)) : mem t u := by
  obtain ⟨u', hu', e⟩ := (hc (σ u)).1 hs
  have := hR.1 u' u (hG.1 t u' ht hu') hu e
  rw [← this]; exact hu'

/-- Two faces of `T` with the same image are equal. -/
theorem corr_inj (hG : Good mem n T) (hR : Relabel mem mem' n σ T U) {t t' : α} (ht : T t)
    (ht' : T t') {s : β} (hc : Corr mem mem' σ t s) (hc' : Corr mem mem' σ t' s) : t = t' := by
  refine hG.2.1 t t' ht ht' (fun u => ⟨fun h => ?_, fun h => ?_⟩)
  · exact corr_back hG hR ht' hc' (hG.1 t u ht h) (corr_mem hc h)
  · exact corr_back hG hR ht hc (hG.1 t' u ht' h) (corr_mem hc' h)

/-- Two images of the same face are equal. -/
theorem corr_inj' (hR : Relabel mem mem' n σ T U) {t : α} {s s' : β} (hs : U s) (hs' : U s')
    (hc : Corr mem mem' σ t s) (hc' : Corr mem mem' σ t s') : s = s' :=
  hR.2.2.2 s s' hs hs' (fun w => by rw [hc w, hc' w])

theorem transfer_conn (hG : Good mem n T) (hR : Relabel mem mem' n σ T U) {Kp' : Nat → Nat → Prop}
    (hc : Conn mem' Kp' U) : Conn mem (fun u v => Kp' (σ u) (σ v)) T := by
  have key : ∀ s s', Reach mem' Kp' U s s' → U s → ∀ t t', T t → T t' → Corr mem mem' σ t s →
      Corr mem mem' σ t' s' → Reach mem (fun u v => Kp' (σ u) (σ v)) T t t' := by
    intro s s' hr
    induction hr with
    | refl =>
      intro _ t t' ht ht' hc1 hc2
      rw [corr_inj hG hR ht ht' hc1 hc2]; exact Reach.refl _
    | @tail m s' _ ha ih =>
      intro hs t t' ht ht' hc1 hc2
      obtain ⟨hm, hs', hne, x, y, hxy, h1, h2, h3, h4, hk⟩ := ha
      obtain ⟨tm, htm, hcm⟩ := hR.2.2.1 m hm
      have r := ih hs t tm ht htm hc1 hcm
      obtain ⟨u, hu, rfl⟩ := (hcm x).1 h1
      obtain ⟨v, hv, rfl⟩ := (hcm y).1 h2
      have hun := hG.1 tm u htm hu; have hvn := hG.1 tm v htm hv
      refine Reach.tail r ⟨htm, ht', fun e => ?_, u, v, fun e => hxy (e ▸ rfl), hu, hv,
        corr_back hG hR ht' hc2 hun h3, corr_back hG hR ht' hc2 hvn h4, hk⟩
      rw [e] at hcm
      exact hne (corr_inj' hR hm hs' hcm hc2)
  intro t t' ht ht'
  obtain ⟨s, hs, hcs⟩ := hR.2.1 t ht
  obtain ⟨s', hs', hcs'⟩ := hR.2.1 t' ht'
  exact key s s' (hc s s' hs hs') hs t t' ht ht' hcs hcs'

theorem transfer_forest (hG : Good mem n T) (hR : Relabel mem mem' n σ T U) {Kp' : Nat → Nat → Prop}
    (hF : Forest mem' Kp' U) : Forest mem (fun u v => Kp' (σ u) (σ v)) T := by
  intro t1 t2 u v ht1 ht2 hne huv m1u m1v m2u m2v hk hr
  have hun := hG.1 t1 u ht1 m1u; have hvn := hG.1 t1 v ht1 m1v
  have key : ∀ t t', Reach mem (delE (fun u v => Kp' (σ u) (σ v)) u v) T t t' → T t → ∀ s s', U s → U s' →
      Corr mem mem' σ t s → Corr mem mem' σ t' s' → Reach mem' (delE Kp' (σ u) (σ v)) U s s' := by
    intro t t' hr
    induction hr with
    | refl =>
      intro _ s s' hs hs' hc1 hc2
      rw [corr_inj' hR hs hs' hc1 hc2]; exact Reach.refl _
    | @tail m t' _ ha ih =>
      intro ht s s' hs hs' hc1 hc2
      obtain ⟨hm, ht', hmt, x, y, hxy, h1, h2, h3, h4, hk, d1, d2⟩ := ha
      obtain ⟨sm, hsm, hcm⟩ := hR.2.1 m hm
      have hxn := hG.1 m x hm h1; have hyn := hG.1 m y hm h2
      refine Reach.tail (ih ht s sm hs hsm hc1 hcm) ⟨hsm, hs', fun e => ?_, σ x, σ y,
        fun e => hxy (hR.1 x y hxn hyn e), corr_mem hcm h1, corr_mem hcm h2, corr_mem hc2 h3,
        corr_mem hc2 h4, hk, fun ⟨e1, e2⟩ => d1 ⟨hR.1 x u hxn hun e1, hR.1 y v hyn hvn e2⟩,
        fun ⟨e1, e2⟩ => d2 ⟨hR.1 x v hxn hvn e1, hR.1 y u hyn hun e2⟩⟩
      rw [e] at hcm
      exact hmt (corr_inj hG hR hm ht' hcm hc2)
  obtain ⟨s1, hs1, hc1⟩ := hR.2.1 t1 ht1
  obtain ⟨s2, hs2, hc2⟩ := hR.2.1 t2 ht2
  refine hF s1 s2 (σ u) (σ v) hs1 hs2 (fun e => ?_) (fun e => huv (hR.1 u v hun hvn e))
    (corr_mem hc1 m1u) (corr_mem hc1 m1v) (corr_mem hc2 m2u) (corr_mem hc2 m2v) hk
    (key t1 t2 hr ht1 s1 s2 hs1 hs2 hc1 hc2)
  rw [← e] at hc2
  exact hne (corr_inj hG hR ht1 ht2 hc1 hc2)

theorem transfer_ie (hG : Good mem n T) (hR : Relabel mem mem' n σ T U) {x y : Nat} (hx : x < n)
    (hy : y < n) : IntEdge mem' U (σ x) (σ y) ↔ IntEdge mem T x y := by
  constructor
  · rintro ⟨hxy, s, s', hs, hs', hne, h1, h2, h3, h4⟩
    obtain ⟨t, ht, hc⟩ := hR.2.2.1 s hs
    obtain ⟨t', ht', hc'⟩ := hR.2.2.1 s' hs'
    refine ⟨fun e => hxy (e ▸ rfl), t, t', ht, ht', fun e => ?_, corr_back hG hR ht hc hx h1,
      corr_back hG hR ht hc hy h2, corr_back hG hR ht' hc' hx h3, corr_back hG hR ht' hc' hy h4⟩
    rw [e] at hc
    exact hne (corr_inj' hR hs hs' hc hc')
  · rintro ⟨hxy, t, t', ht, ht', hne, h1, h2, h3, h4⟩
    obtain ⟨s, hs, hc⟩ := hR.2.1 t ht
    obtain ⟨s', hs', hc'⟩ := hR.2.1 t' ht'
    refine ⟨fun e => hxy (hR.1 x y hx hy e), s, s', hs, hs', fun e => ?_, corr_mem hc h1,
      corr_mem hc h2, corr_mem hc' h3, corr_mem hc' h4⟩
    rw [e] at hc
    exact hne (corr_inj hG hR ht ht' hc hc')

/-- Vertices of `U` are images of vertices `< n`. -/
theorem relabel_vert (hG : Good mem n T) (hR : Relabel mem mem' n σ T U) {s : β} (hs : U s) {w : Nat}
    (hw : mem' s w) : ∃ u, u < n ∧ σ u = w := by
  obtain ⟨t, ht, hc⟩ := hR.2.2.1 s hs
  obtain ⟨u, hu, e⟩ := (hc w).1 hw
  exact ⟨u, hG.1 t u ht hu, e⟩

/-- **Transfer of the rim-forest conclusion along a relabelling.** -/
theorem transfer_rim (hG : Good mem n T) (hC : Claim mem n T) (hR : Relabel mem mem' n σ T U)
    {Kp' : Nat → Nat → Prop} (hS : Symm Kp') (hc : Conn mem' Kp' U) (hF : Forest mem' Kp' U) :
    RimRes mem n (fun u v => Kp' (σ u) (σ v)) T :=
  hC _ (fun _ _ h => hS _ _ h) (transfer_conn hG hR hc) (transfer_forest hG hR hF)

end Transfer

end ConvexUnfolding.SectionI.H1Cert.Dual
