module

public import ConvexUnfolding.Nets.Strong.StrongTreeChecker
public import ConvexUnfolding.Input.BinaryTargetCounting
public import ConvexUnfolding.Nets.Assembly.TargetWitnessCount

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The strong target: developments that are simple polygons

Module `ConvexUnfolding.Nets.Strong.StrongTarget`.

New definitions, built exactly like the inherited weak ones
(`BinaryTarget.accepts`, `acceptsPadded`, `count`, `language`, which are not
changed):

* `StrongTarget.check m mask`: the inherited front end (`checkMesh`,
  `checkRoute` on the computed traversal) followed by the strong record checker
  `StrongTreeChecker.check` (inherited `DeterministicTreeChecker.check` plus the
  exact closed-contact test of every pair of faces against its glued part);
* `StrongTarget.accepts`, `acceptsPadded`, `count`, `language`.

Proved:

* `check_eq`: `check m mask = (MaskAdapter.check m mask && checkStrong …)`;
* `accepts_weak`, `acceptsPadded_weak`: strong acceptance implies weak acceptance;
* `count_le : StrongTarget.count bits ≤ BinaryTarget.count bits`;
* `padded_count_eq`, `accepted_padded_unique`, `count_positive_iff`,
  `framework_count_eq`, `language_iff_framework_witness` (the strong analogues
  of the counting facts, used for NP and #P membership);
* `accepts_iff` (**exact characterization**, any ordered field `K`): strong
  acceptance holds iff the mesh parses, the mask is a spanning tree of the dual
  graph with the inherited geometric semantics (`accepts_iff_tree_geometric`),
  **and** every development of the computed traversal records with glued
  designated hinges, the physical metrics and disjoint open triangles has
  closed faces meeting only in their glued parts (`StrongDevelopment`);
  `accepts_iff_exists` is the same with one such development.

The glued part is expressed in the traversal order of the computed records
(`MaskAdapter.records m (traversal m mask)`), where `glueMask` is exactly the
corner identification through retained hinges
(`StrongTreeChecker.top_eq_iff_identified`). Restating it in the original face
numbering of the mesh is not done here.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Strong.StrongTarget

open ConvexUnfolding.CountingBridge ConvexUnfolding.MachineCounting
open ConvexUnfolding.BinaryTarget
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI.Strong.StrongTreeChecker

/-- The strong mask check: the inherited front end, then the strong record checker. -/
def check (m : MaskAdapter.Mesh) (mask : List Bool) : Bool :=
  let r := MaskAdapter.traversal m mask
  MaskAdapter.checkMesh m && MaskAdapter.checkRoute m mask r &&
    StrongTreeChecker.check (MaskAdapter.records m r)

def accepts (bits mask : Complexity.Word) : Bool :=
  match parseMesh bits with
  | none => false
  | some m => check m mask

def acceptsPadded (bits witness : Complexity.Word) : Bool :=
  match parseMesh bits with
  | none => false
  | some m => paddedCheck m.edges.length (3*bits.length) (check m) witness

/-- One count for each literal labeled mask passing the strong check. -/
def count (bits : Complexity.Word) : Nat :=
  match parseMesh bits with
  | none => 0
  | some m => countWords m.edges.length (check m)

def language : Complexity.Language := fun bits => ∃mask : Complexity.Word, accepts bits mask=true

/-- The strong check is the weak check plus the closed-contact scan. -/
theorem check_eq (m : MaskAdapter.Mesh) (mask : List Bool) :
    check m mask=(MaskAdapter.check m mask &&
      checkStrong (MaskAdapter.records m (MaskAdapter.traversal m mask))
        (DeterministicTreeChecker.candidate (MaskAdapter.records m (MaskAdapter.traversal m mask)))) := by
  simp only [check, MaskAdapter.check, StrongTreeChecker.check, Bool.and_assoc]

theorem check_weak (m : MaskAdapter.Mesh) (mask : List Bool) (h : check m mask=true) :
    MaskAdapter.check m mask=true := by
  rw [check_eq, Bool.and_eq_true] at h
  exact h.1

theorem accepts_weak (bits mask : Complexity.Word) (h : accepts bits mask=true) :
    BinaryTarget.accepts bits mask=true := by
  unfold accepts at h
  unfold BinaryTarget.accepts
  cases hm : parseMesh bits with
  | none => simp [hm] at h
  | some m => simp only [hm] at h ⊢; exact check_weak m mask h

theorem paddedCheck_mono (e T : Nat) (c d : Complexity.Word → Bool) (hcd : ∀ w, c w=true → d w=true)
    (w : Complexity.Word) (h : paddedCheck e T c w=true) : paddedCheck e T d w=true := by
  simp only [paddedCheck, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, hcd _ h.2⟩

theorem acceptsPadded_weak (bits w : Complexity.Word) (h : acceptsPadded bits w=true) :
    BinaryTarget.acceptsPadded bits w=true := by
  unfold acceptsPadded at h
  unfold BinaryTarget.acceptsPadded
  cases hm : parseMesh bits with
  | none => simp [hm] at h
  | some m =>
    simp only [hm] at h ⊢
    exact paddedCheck_mono _ _ _ _ (check_weak m) w h

theorem sumWords_mono (n : Nat) (f g : Complexity.Word → Nat) (h : ∀ w, f w≤g w) :
    sumWords n f≤sumWords n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    simp only [sumWords]
    exact Nat.add_le_add (ih _ _ (fun w => h _)) (ih _ _ (fun w => h _))

theorem countWords_mono (n : Nat) (c d : Complexity.Word → Bool) (hcd : ∀ w, c w=true → d w=true) :
    countWords n c≤countWords n d := by
  unfold countWords
  apply sumWords_mono
  intro w
  cases hc : c w
  · simp
  · simp [hcd w hc]

/-- **count⁺ ≤ count.** -/
theorem count_le (bits : Complexity.Word) : count bits≤BinaryTarget.count bits := by
  unfold count BinaryTarget.count
  cases hm : parseMesh bits with
  | none => simp
  | some m => exact countWords_mono _ _ _ (check_weak m)

theorem invalid_count_zero (bits : Complexity.Word) (h : parseMesh bits=none) : count bits=0 := by
  simp [count, h]

theorem padded_count_eq (bits : Complexity.Word) :
    countWords (3*bits.length) (acceptsPadded bits)=count bits := by
  cases hm : parseMesh bits with
  | none => simp [acceptsPadded, count, hm, countWords]
  | some m =>
      have he : acceptsPadded bits = paddedCheck m.edges.length (3*bits.length) (check m) := by
        funext w
        simp [acceptsPadded, hm]
      rw [he]
      simpa [count, hm] using
        countWords_paddedCheck m.edges.length (3*bits.length)
          (parseMesh_edge_bound bits m hm) (check m)

theorem accepted_padded_unique (bits witness : Complexity.Word) :
    acceptsPadded bits witness=true ↔
      ∃m : MaskAdapter.Mesh, parseMesh bits=some m ∧
        ∃mask : Complexity.Word, mask.length=m.edges.length ∧ check m mask=true ∧
          witness=padMask (3*bits.length) mask := by
  cases hm : parseMesh bits with
  | none => simp [acceptsPadded, hm]
  | some m =>
      simp only [acceptsPadded, hm, paddedCheck_correct, Option.some.injEq]
      constructor
      · rintro ⟨_, mask, hlen, hcheck, hpad⟩
        exact ⟨m, rfl, mask, hlen, hcheck, hpad⟩
      · rintro ⟨m', rfl, mask, hlen, hcheck, hpad⟩
        exact ⟨parseMesh_edge_bound bits m hm, mask, hlen, hcheck, hpad⟩

theorem check_mask_length (m : MaskAdapter.Mesh) (mask : Complexity.Word) (h : check m mask=true) :
    mask.length=m.edges.length :=
  ((MaskAdapter.check_correct (K:=Rat) m mask).mp (check_weak m mask h)).2.1.1

theorem count_positive_iff (bits : Complexity.Word) : 0<count bits ↔ language bits := by
  cases hm : parseMesh bits with
  | none => simp [count, language, accepts, hm]
  | some m =>
      simp only [count, hm, countWords_pos_iff, language, accepts]
      constructor
      · rintro ⟨mask, _, hcheck⟩
        exact ⟨mask, hcheck⟩
      · rintro ⟨mask, hcheck⟩
        exact ⟨mask, check_mask_length m mask hcheck, hcheck⟩

theorem accepted_length (bits witness : Complexity.Word) (h : acceptsPadded bits witness=true) :
    witness.length=3*bits.length :=
  SectionE.TargetWitnessCount.accepted_length bits witness (acceptsPadded_weak bits witness h)

/-- Identity on accepted words between the bounded and the exact-length domains. -/
def bounded_exact_bijection (bits : Complexity.Word) (bound : Nat) (hbound : 3*bits.length≤bound) :
    CountingSource.SolutionBijection
      {w : Complexity.Word // w.length≤bound ∧ acceptsPadded bits w=true}
      {w : Complexity.Word // w.length=3*bits.length ∧ acceptsPadded bits w=true} where
  forward w := ⟨w.val, accepted_length bits w.val w.property.2, w.property.2⟩
  backward w := ⟨w.val, by rw [w.property.1]; exact hbound, w.property.2⟩
  backward_forward _ := Subtype.ext rfl
  forward_backward _ := Subtype.ext rfl

theorem bounded_count_eq (bits : Complexity.Word) (bound : Nat) (hbound : 3*bits.length≤bound) :
    countBounded bound (acceptsPadded bits)=count bits := by
  calc
    countBounded bound (acceptsPadded bits)=countWords (3*bits.length) (acceptsPadded bits) :=
      countBounded_countWords_bijection _ _ _ _ (bounded_exact_bijection bits bound hbound)
    _=count bits := padded_count_eq bits

theorem framework_count_eq (bits : Complexity.Word) :
    countBounded (Complexity.powerBound 3 1 bits.length) (acceptsPadded bits)=count bits := by
  apply bounded_count_eq
  simp only [Complexity.powerBound_eq, Nat.pow_one]
  omega

theorem language_iff_framework_witness (bits : Complexity.Word) :
    language bits ↔ ∃ witness : Complexity.Word, witness.length≤Complexity.powerBound 3 1 bits.length ∧
      acceptsPadded bits witness=true := by
  rw [← count_positive_iff, ← framework_count_eq, countBounded_pos_iff]

/-! ### Exact characterization -/

variable {K : Type u} [Lean.Grind.Field K]
variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Every development of the computed traversal records (glued designated
hinges, physical metrics, disjoint open triangles) has closed faces meeting
only in their glued parts. -/
def StrongDevelopment (m : MaskAdapter.Mesh) (mask : List Bool) : Prop :=
  ∀ q : Nat → Triangle K,
    TreeGlued (MaskAdapter.records m (MaskAdapter.traversal m mask)).length
      (DeterministicTreeChecker.parent (MaskAdapter.records m (MaskAdapter.traversal m mask)))
      (DeterministicTreeChecker.left (MaskAdapter.records m (MaskAdapter.traversal m mask)))
      (DeterministicTreeChecker.right (MaskAdapter.records m (MaskAdapter.traversal m mask))) q →
    (∀ i, i<(MaskAdapter.records m (MaskAdapter.traversal m mask)).length →
      Develops (q i) (DeterministicTreeChecker.face (MaskAdapter.records m (MaskAdapter.traversal m mask)) i)) →
    PairwiseDisjoint (MaskAdapter.records m (MaskAdapter.traversal m mask)).length q →
    StrongContact (MaskAdapter.records m (MaskAdapter.traversal m mask)) q

theorem check_iff_weak_strong (m : MaskAdapter.Mesh) (mask : List Bool) :
    check m mask=true ↔ MaskAdapter.check m mask=true ∧ StrongDevelopment (K:=K) m mask := by
  constructor
  · intro h
    have hw := check_weak m mask h
    simp only [check, Bool.and_eq_true] at h
    exact ⟨hw, ((check_correct_forall (K:=K) _).mp h.2).2⟩
  · rintro ⟨hw, hs⟩
    have hw' := hw
    simp only [MaskAdapter.check, Bool.and_eq_true] at hw'
    simp only [check, Bool.and_eq_true]
    exact ⟨hw'.1, (check_correct_forall (K:=K) _).mpr ⟨hw'.2, hs⟩⟩

/-- **Exact characterization of strong acceptance.** -/
theorem accepts_iff (bits mask : Complexity.Word) :
    accepts bits mask=true ↔ ∃m : MaskAdapter.Mesh, parseMesh bits=some m ∧
      mask.length=m.edges.length ∧ mask.count true+1=m.faces.length ∧
      MaskAdapter.MaskConnected m mask ∧ MaskAdapter.Geometric (K:=K) m mask ∧
      StrongDevelopment (K:=K) m mask := by
  cases hm : parseMesh bits with
  | none => simp [accepts, hm]
  | some m =>
      simp only [accepts, hm, Option.some.injEq]
      rw [check_iff_weak_strong (K:=K)]
      constructor
      · rintro ⟨hw, hs⟩
        obtain ⟨h1, h2, h3, h4⟩ := (MaskAdapter.check_on_valid_mesh (K:=K) m mask
          (parseMesh_valid bits m hm)).mp hw
        exact ⟨m, rfl, h1, h2, h3, h4, hs⟩
      · rintro ⟨m', hmm, h1, h2, h3, h4, hs⟩
        subst hmm
        exact ⟨(MaskAdapter.check_on_valid_mesh (K:=K) _ mask
          (parseMesh_valid bits _ hm)).mpr ⟨h1, h2, h3, h4⟩, hs⟩

/-- The same characterization with one strongly non-overlapping development
of the traversal records. -/
theorem accepts_iff_exists (bits mask : Complexity.Word) :
    accepts bits mask=true ↔ ∃m : MaskAdapter.Mesh, parseMesh bits=some m ∧
      MaskAdapter.checkMesh m=true ∧
      MaskAdapter.checkRoute m mask (MaskAdapter.traversal m mask)=true ∧
      DeterministicTreeChecker.InputValid (MaskAdapter.records m (MaskAdapter.traversal m mask)) ∧
      ∃ q : Nat → Triangle K,
        TreeGlued (MaskAdapter.records m (MaskAdapter.traversal m mask)).length
          (DeterministicTreeChecker.parent (MaskAdapter.records m (MaskAdapter.traversal m mask)))
          (DeterministicTreeChecker.left (MaskAdapter.records m (MaskAdapter.traversal m mask)))
          (DeterministicTreeChecker.right (MaskAdapter.records m (MaskAdapter.traversal m mask))) q ∧
        (∀ i, i<(MaskAdapter.records m (MaskAdapter.traversal m mask)).length →
          Develops (q i) (DeterministicTreeChecker.face
            (MaskAdapter.records m (MaskAdapter.traversal m mask)) i)) ∧
        PairwiseDisjoint (MaskAdapter.records m (MaskAdapter.traversal m mask)).length q ∧
        StrongContact (MaskAdapter.records m (MaskAdapter.traversal m mask)) q := by
  cases hm : parseMesh bits with
  | none => simp [accepts, hm]
  | some m =>
      simp only [accepts, hm, Option.some.injEq, check, Bool.and_eq_true]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨m, rfl, h1, h2, (check_correct (K:=K) _).mp h3⟩
      · rintro ⟨m', hmm, h1, h2, h3⟩
        subst hmm
        exact ⟨⟨h1, h2⟩, (check_correct (K:=K) _).mpr h3⟩

end ConvexUnfolding.SectionI.Strong.StrongTarget
