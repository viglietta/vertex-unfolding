module

public import ConvexUnfolding.Nets.Guards.DualForest
public import ConvexUnfolding.Nets.Guards.H1Forest
public import ConvexUnfolding.Polyhedron.Generator.GuardPlanData

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Lemma H2.1 on the template: a dual spanning tree gives a rim forest

Faces are vertex triples with `mem3 t u := u = t.1 ∨ u = t.2.1 ∨ u = t.2.2`. The inherited stacking
order `ConvexUnfolding.SectionC.FixedGuardData.templateParents` inserts the
vertices `3, …, 70` one at a time into a face of the current triangulation, starting from
`(0,1,2)`. `runL` replays it (each new face rotated to its orientation in `templateFaces` when it
occurs there), and one kernel check (`stack_ok`, `decide +kernel`) shows that every insertion is
valid (fresh vertex `n`, distinct corners `< n`, the face present) and that the final face list has
exactly the members of the frozen `templateFaces`. Then `DualForest.step_good`/`step_claim`, by
induction along the insertion order, give:

* `template_good`: `Good mem3 71 (· ∈ templateFaces)` (vertices `< 71`, faces determined by their
  vertex sets, every vertex pair on at most two faces);
* `template_claim`: every symmetric kept-hinge relation `Kp` whose dual graph on the 137 template
  faces is connected and acyclic (`Conn`, `Forest`) has a parent function `par` with heights such that
  the interior cut edges (`IntEdge ∧ ¬ Kp`) are exactly the parent edges `{z, par z}` of the helpers;
* `template_rimForest`: that `par` is an `IsRimForest` (`ForestSemantics`), with the same
  cut-edge characterisation;
* `template_tag`: with `rimForest_tag`, **every connected acyclic kept-hinge set of the template
  fires a frozen edge or hub tag** of its cut forest.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionI.H1Cert.Dual

/-- Vertex membership of a triple. -/
def mem3 (t : Nat × Nat × Nat) (u : Nat) : Prop := u = t.1 ∨ u = t.2.1 ∨ u = t.2.2

/-- Boolean equality of triples. -/
def teq (s t : Nat × Nat × Nat) : Bool := s.1 == t.1 && s.2.1 == t.2.1 && s.2.2 == t.2.2

theorem teq_iff (s t : Nat × Nat × Nat) : teq s t = true ↔ s = t := by
  obtain ⟨a, b, c⟩ := s; obtain ⟨d, e, f⟩ := t
  simp [teq, and_assoc]

/-- Boolean membership of a triple in a list. -/
def tin (t : Nat × Nat × Nat) (L : List (Nat × Nat × Nat)) : Bool := L.any (teq t)

theorem tin_iff (t : Nat × Nat × Nat) (L : List (Nat × Nat × Nat)) : tin t L = true ↔ t ∈ L := by
  unfold tin
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, h⟩; rw [(teq_iff t x).1 h]; exact hx
  · intro h; exact ⟨t, h, (teq_iff t t).2 rfl⟩

def rot1 (t : Nat × Nat × Nat) : Nat × Nat × Nat := (t.2.1, t.2.2, t.1)
def rot2 (t : Nat × Nat × Nat) : Nat × Nat × Nat := (t.2.2, t.1, t.2.1)

/-- The rotation of `t` present in `L` (if any). -/
def rotPick (L : List (Nat × Nat × Nat)) (t : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if tin t L then t else if tin (rot1 t) L then rot1 t else rot2 t

/-- The rotation of `t` present in `templateFaces`, if any. -/
def rotTo (t : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if tin t templateFaces then t else if tin (rot1 t) templateFaces then rot1 t
  else if tin (rot2 t) templateFaces then rot2 t else t

/-- One insertion: replace (the present rotation of) `s.1 = (a,b,c)` by `(n,a,b), (n,b,c), (n,c,a)`. -/
def stepL (L : List (Nat × Nat × Nat)) (s : (Nat × Nat × Nat) × Nat) : List (Nat × Nat × Nat) :=
  L.filter (fun t => !teq t (rotPick L s.1)) ++
    [rotTo (s.2, s.1.1, s.1.2.1), rotTo (s.2, s.1.2.1, s.1.2.2), rotTo (s.2, s.1.2.2, s.1.1)]

/-- Replay an insertion order. -/
def runL : List (Nat × Nat × Nat) → List ((Nat × Nat × Nat) × Nat) → List (Nat × Nat × Nat)
  | L, [] => L
  | L, s :: ss => runL (stepL L s) ss

/-- Validity of an insertion order from `L` with next vertex `n`. -/
def stackOK : List (Nat × Nat × Nat) → Nat → List ((Nat × Nat × Nat) × Nat) → Bool
  | _, _, [] => true
  | L, n, s :: ss =>
    (s.2 == n && decide (s.1.1 < n) && decide (s.1.2.1 < n) && decide (s.1.2.2 < n) &&
      !(s.1.1 == s.1.2.1) && !(s.1.2.1 == s.1.2.2) && !(s.1.2.2 == s.1.1) && tin (rotPick L s.1) L) &&
      stackOK (stepL L s) (n + 1) ss

theorem mem3_rot1 (t : Nat × Nat × Nat) (u : Nat) : mem3 (rot1 t) u ↔ mem3 t u := by
  obtain ⟨a, b, c⟩ := t
  unfold mem3 rot1; dsimp only; constructor <;> intro h <;> omega

theorem mem3_rot2 (t : Nat × Nat × Nat) (u : Nat) : mem3 (rot2 t) u ↔ mem3 t u := by
  obtain ⟨a, b, c⟩ := t
  unfold mem3 rot2; dsimp only; constructor <;> intro h <;> omega

theorem mem3_rotPick (L : List (Nat × Nat × Nat)) (t : Nat × Nat × Nat) (u : Nat) :
    mem3 (rotPick L t) u ↔ mem3 t u := by
  unfold rotPick
  split
  · exact Iff.rfl
  · split
    · exact mem3_rot1 t u
    · exact mem3_rot2 t u

theorem mem3_rotTo (t : Nat × Nat × Nat) (u : Nat) : mem3 (rotTo t) u ↔ mem3 t u := by
  unfold rotTo
  split
  · exact Iff.rfl
  · split
    · exact mem3_rot1 t u
    · split
      · exact mem3_rot2 t u
      · exact Iff.rfl

theorem mem_stepL (L : List (Nat × Nat × Nat)) (s : (Nat × Nat × Nat) × Nat) (t : Nat × Nat × Nat) :
    t ∈ stepL L s ↔ (t ∈ L ∧ t ≠ rotPick L s.1) ∨ t = rotTo (s.2, s.1.1, s.1.2.1) ∨
      t = rotTo (s.2, s.1.2.1, s.1.2.2) ∨ t = rotTo (s.2, s.1.2.2, s.1.1) := by
  unfold stepL
  rw [List.mem_append, List.mem_filter]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Bool.not_eq_true']
  constructor
  · rintro (⟨h1, h2⟩ | h)
    · refine Or.inl ⟨h1, fun e => ?_⟩
      rw [(teq_iff _ _).2 e] at h2; exact Bool.noConfusion h2
    · exact Or.inr h
  · rintro (⟨h1, h2⟩ | h)
    · refine Or.inl ⟨h1, ?_⟩
      cases e : teq t (rotPick L s.1)
      · rfl
      · exact absurd ((teq_iff _ _).1 e) h2
    · exact Or.inr h

/-- One valid insertion is a `StepGeom`. -/
theorem stepGeom_of (L : List (Nat × Nat × Nat)) (n : Nat) (s : (Nat × Nat × Nat) × Nat)
    (hs : s.2 = n) (ha : s.1.1 < n) (hb : s.1.2.1 < n) (hc : s.1.2.2 < n) (hab : s.1.1 ≠ s.1.2.1)
    (hbc : s.1.2.1 ≠ s.1.2.2) (hca : s.1.2.2 ≠ s.1.1) (hT : rotPick L s.1 ∈ L) (hn : 3 ≤ n)
    (hG : Good mem3 n (· ∈ L)) :
    StepGeom mem3 (· ∈ L) (· ∈ stepL L s) (rotPick L s.1) (rotTo (s.2, s.1.1, s.1.2.1))
      (rotTo (s.2, s.1.2.1, s.1.2.2)) (rotTo (s.2, s.1.2.2, s.1.1)) s.1.1 s.1.2.1 s.1.2.2 n := by
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_, fun g => mem_stepL L s g,
    ha, hb, hc, hab, hbc, hca, hn, hT, hG⟩
  · rw [mem3_rotPick]; exact Iff.rfl
  · rw [mem3_rotTo, hs]; exact Iff.rfl
  · rw [mem3_rotTo, hs]; exact Iff.rfl
  · rw [mem3_rotTo, hs]; exact Iff.rfl

/-- Induction along a valid insertion order. -/
theorem run_inv : ∀ (ss : List ((Nat × Nat × Nat) × Nat)) (L : List (Nat × Nat × Nat)) (n : Nat),
    stackOK L n ss = true → 3 ≤ n → Good mem3 n (· ∈ L) → Claim mem3 n (· ∈ L) →
    Good mem3 (n + ss.length) (· ∈ runL L ss) ∧ Claim mem3 (n + ss.length) (· ∈ runL L ss)
  | [], L, n, _, _, hG, hC => ⟨hG, hC⟩
  | s :: ss, L, n, h, hn, hG, hC => by
    unfold stackOK at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs, ha⟩, hb⟩, hc⟩, hab⟩, hbc⟩, hca⟩, hT⟩, hrest⟩ := h
    have H := stepGeom_of L n s hs ha hb hc hab hbc hca ((tin_iff _ _).1 hT) hn hG
    have ih := run_inv ss (stepL L s) (n + 1) hrest (by omega) (step_good H) (step_claim H hC)
    have e : n + 1 + ss.length = n + (s :: ss).length := by simp only [List.length_cons]; omega
    rw [e] at ih
    exact ih

/-- **The inherited stacking order is valid and ends in the frozen template.** -/
theorem stack_ok :
    (stackOK [(0, 1, 2)] 3 ConvexUnfolding.SectionC.FixedGuardData.templateParents &&
      ConvexUnfolding.SectionC.FixedGuardData.templateParents.length == 68 &&
      (runL [(0, 1, 2)] ConvexUnfolding.SectionC.FixedGuardData.templateParents).all (fun t => tin t templateFaces) &&
      templateFaces.all (fun t => tin t (runL [(0, 1, 2)] ConvexUnfolding.SectionC.FixedGuardData.templateParents))) = true := by
  decide +kernel

theorem base_tri (u : Nat) : mem3 (0, 1, 2) u ↔ u = 0 ∨ u = 1 ∨ u = 2 := Iff.rfl

theorem stack_final : Good mem3 71 (· ∈ runL [(0, 1, 2)] ConvexUnfolding.SectionC.FixedGuardData.templateParents) ∧
    Claim mem3 71 (· ∈ runL [(0, 1, 2)] ConvexUnfolding.SectionC.FixedGuardData.templateParents) := by
  have h := stack_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, _⟩, _⟩ := h
  have hT0 : ∀ g : Nat × Nat × Nat, g ∈ [(0, 1, 2)] ↔ g = (0, 1, 2) := fun g => List.mem_singleton
  have r := run_inv _ [(0, 1, 2)] 3 h1 (Nat.le_refl 3) (base_good (0, 1, 2) base_tri _ hT0)
    (base_claim (0, 1, 2) _ hT0)
  rw [h2] at r
  exact r

/-- The replayed faces are exactly the template faces. -/
theorem stack_mem (t : Nat × Nat × Nat) :
    t ∈ runL [(0, 1, 2)] ConvexUnfolding.SectionC.FixedGuardData.templateParents ↔ t ∈ templateFaces := by
  have h := stack_ok
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨_, h3⟩, h4⟩ := h
  exact ⟨fun ht => (tin_iff _ _).1 (h3 t ht), fun ht => (tin_iff _ _).1 (h4 t ht)⟩

theorem stack_pred : (fun t => t ∈ runL [(0, 1, 2)] ConvexUnfolding.SectionC.FixedGuardData.templateParents) =
    (fun t => t ∈ templateFaces) := funext fun t => propext (stack_mem t)

/-- The template triangulation satisfies the stacking invariants. -/
theorem template_good : Good mem3 71 (· ∈ templateFaces) := by
  have := stack_final.1; rw [stack_pred] at this; exact this

/-- **Lemma H2.1 on the template (relational form).** -/
theorem template_claim : Claim mem3 71 (· ∈ templateFaces) := by
  have := stack_final.2; rw [stack_pred] at this; exact this

/-! ## Rim forests -/

/-- Template face edges are adjacencies (`adj`), checked on all faces. -/
theorem adj_faces : templateFaces.all (fun t =>
    (adj t.1).elem t.2.1 && (adj t.1).elem t.2.2 && (adj t.2.1).elem t.1 && (adj t.2.1).elem t.2.2 &&
      (adj t.2.2).elem t.1 && (adj t.2.2).elem t.2.1) = true := by
  decide +kernel

theorem adj_of_face {t : Nat × Nat × Nat} (ht : t ∈ templateFaces) {x y : Nat} (hx : mem3 t x)
    (hy : mem3 t y) (hxy : x ≠ y) : y ∈ adj x := by
  have h := (List.all_eq_true.1 adj_faces) t ht
  simp only [Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  unfold mem3 at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first | exact absurd rfl hxy | assumption

/-- **Lemma H2.1 on the template.** A symmetric kept-hinge relation whose dual graph on the 137
template faces is connected and acyclic has a rim forest `par` whose parent edges are exactly the
interior cut edges. -/
theorem template_rimForest (Kp : Nat → Nat → Prop) (hS : Symm Kp)
    (hc : Conn mem3 Kp (· ∈ templateFaces)) (hF : Forest mem3 Kp (· ∈ templateFaces)) :
    ∃ par : Nat → Nat, IsRimForest par ∧
      (∀ z, IsHelper z → IntEdge mem3 (· ∈ templateFaces) z (par z) ∧ ¬ Kp z (par z)) ∧
      (∀ x y, IntEdge mem3 (· ∈ templateFaces) x y → ¬ Kp x y →
        (IsHelper x ∧ par x = y) ∨ (IsHelper y ∧ par y = x)) := by
  obtain ⟨par, ht, c1, c2⟩ := template_claim Kp hS hc hF
  refine ⟨par, ⟨fun z hz => ?_, ht, fun z hz => (c1 z hz.1 hz.2).2.2.2⟩, fun z hz => ?_,
    fun x y hie hk => ?_⟩
  · obtain ⟨_, ⟨hne, t, _, htT, _, _, h1, h2, _, _⟩, _, _⟩ := c1 z hz.1 hz.2
    exact adj_of_face htT h1 h2 hne
  · exact ⟨(c1 z hz.1 hz.2).2.1, (c1 z hz.1 hz.2).2.2.1⟩
  · rcases c2 x y hie hk with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨⟨h1, h2⟩, h3⟩
    · exact Or.inr ⟨⟨h1, h2⟩, h3⟩

/-- **H1, combinatorial core, for a dual spanning tree of the template.** If the kept hinges
connect the 137 template faces without a cycle, then the cut forest fires a frozen tag. -/
theorem template_tag (Kp : Nat → Nat → Prop) (hS : Symm Kp)
    (hc : Conn mem3 Kp (· ∈ templateFaces)) (hF : Forest mem3 Kp (· ∈ templateFaces)) :
    ∃ par : Nat → Nat, IsRimForest par ∧
      (∀ x y, IntEdge mem3 (· ∈ templateFaces) x y → ¬ Kp x y →
        (IsHelper x ∧ par x = y) ∨ (IsHelper y ∧ par y = x)) ∧
      (∀ z, IsHelper z → IntEdge mem3 (· ∈ templateFaces) z (par z) ∧ ¬ Kp z (par z)) ∧
      ((∃ t, t ∈ edgeTags ∧ par t.1 = t.2.1 ∧ (∀ z ∈ members t.2.2.1 t.1, Anc par t.1 z) ∧
          (∀ z ∈ members t.2.2.2 t.1, ¬ Anc par t.1 z)) ∨
        (∃ t, t ∈ hubTags ∧ arcB (par 3) = !(t.1 == 1) ∧ (∀ z ∈ members t.2.1 3, Sec par t.1 z) ∧
          (∀ z ∈ members t.2.2 3, ¬ Sec par t.1 z))) := by
  obtain ⟨par, hR, h1, h2⟩ := template_rimForest Kp hS hc hF
  exact ⟨par, hR, h2, h1, rimForest_tag par hR⟩

end ConvexUnfolding.SectionI.H1Cert
