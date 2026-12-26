module

public import ConvexUnfolding.Machines.Verifier.TreeCheck
public import ConvexUnfolding.Input.BinaryTargetCounting
public import ConvexUnfolding.Nets.Assembly.TargetMembership

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered `paddedCheck` and the conditional assembly of the verifier

Unconditional results (every program `PolyTime` on every input word):

* `dropBits`, `takeBits`: drop / take as many witness bits as a counter word has
  cells (`dropBits_spec`, `takeBits_spec`).
* `paddedPart front recW edgeCtr`: on `pairWords bits witness` it computes the
  literal `paddedCheck` conjunction with `total = 3*bits.length` and mask
  `witness.take e`, where `e` is the length of `edgeCtr bits`, followed by
  `front` and the registered `TreeCheck.checkW` on `recW (pairWords bits mask)`.
  `paddedPart_polyTime` holds for arbitrary registered `front`, `recW`, `edgeCtr`.

**Conditional assembly lemma** (`verifier_of_stages`).
* `parseOk` is registered and its first bit is `(parseMesh bits).isSome`;
* `edgeCtr` is registered and on parsed input its length is `m.edges.length`;
* `front` is registered and its first bit on `pairWords bits mask` is
  `checkMesh m && checkRoute m mask (traversal m mask)` for the parsed mesh `m`;
* `recW` is registered and, whenever that front bit is true, returns
  `encodeList ws` with `ws` representing `records m (traversal m mask)` in the
  record format `LayoutPlace.RepRecord` (unary parent and corner labels).

Given these, `verifierW parseOk front recW edgeCtr` is registered and its first
output bit equals the unchanged `BinaryTarget.acceptsPadded bits witness` for all
words; `target_inNP_of_stages` and `target_inSharpP_of_stages` then follow from
the inherited `TargetMembership` transfers. None of the four hypotheses is
discharged here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.PaddedAssembly

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.SignedRationalField
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionG.PairOverlap
open ConvexUnfolding.SectionG.LayoutTools
open ConvexUnfolding.SectionG.LayoutPlace

/-! ### Dropping and taking witness bits by a counter -/

/-- On `pairWords w c`: `w.drop c.length`. -/
def dropBits : Prog := iterateWord RegisteredWordViews.tailWord

theorem dropBits_polyTime : PolyTime dropBits :=
  iterateWord_polyTime_of_nonexpanding _ RegisteredWordViews.tailWord_polyTime
    (fun a => by simp [RegisteredWordViews.tailWord])

theorem iter_tail (k : Nat) : ∀ w : Complexity.Word, iter RegisteredWordViews.tailWord k w=w.drop k := by
  induction k with
  | zero => intro w; rfl
  | succ k ih =>
    intro w
    rw [iter_succ, ih]
    simp [RegisteredWordViews.tailWord]

theorem dropBits_spec (w c : Complexity.Word) : dropBits (pairWords w c)=w.drop c.length := by
  rw [dropBits, iterateWord_pair, iter_tail]

/-- One round on `pairWords source acc`: move the first source bit to the end of `acc`. -/
def takeStep : Prog :=
  condWord (fun a => nonemptyWord (firstWord a))
    (fun a => pairWords (RegisteredWordViews.tailWord (firstWord a))
      (appendWord (pairWords (secondWord a) (RegisteredWordViews.headWord (firstWord a)))))
    (fun a => a)

theorem takeStep_polyTime : PolyTime takeStep := by
  apply condWord_polyTime _ _ _
    (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime firstWord_polyTime)
    _ polyTime_id
  exact pairWith_polyTime _ _
    (polyTime_comp (g:=RegisteredWordViews.tailWord) RegisteredWordViews.tailWord_polyTime
      firstWord_polyTime)
    (polyTime_comp (g:=appendWord) appendWord_polyTime
      (pairWith_polyTime _ _ secondWord_polyTime
        (polyTime_comp (g:=RegisteredWordViews.headWord) RegisteredWordViews.headWord_polyTime
          firstWord_polyTime)))

theorem takeStep_length (a : Complexity.Word) : (takeStep a).length≤a.length := by
  rw [takeStep, condWord_spec, nonemptyWord_spec]
  by_cases h : firstWord a=[]
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, decide_true, List.headD_cons, ite_true]
    have hm := pair_measure a
    have hpos : 0<(firstWord a).length := List.length_pos_iff.mpr h
    simp only [Complexity.pairWords_length, appendWord_pair, List.length_append,
      RegisteredWordViews.headWord_spec, List.length_cons, List.length_nil,
      RegisteredWordViews.tailWord, List.length_tail]
    omega

theorem iter_take (k : Nat) : ∀ src acc : Complexity.Word,
    iter takeStep k (pairWords src acc)=pairWords (src.drop k) (acc++src.take k) := by
  induction k with
  | zero => intro src acc; simp
  | succ k ih =>
    intro src acc
    rw [iter_succ]
    cases src with
    | nil =>
      have h : takeStep (pairWords [] acc)=pairWords [] acc := by
        simp [takeStep, condWord_spec, nonemptyWord_spec]
      rw [h, ih]
      simp
    | cons b src =>
      have h : takeStep (pairWords (b::src) acc)=pairWords src (acc++[b]) := by
        simp [takeStep, condWord_spec, nonemptyWord_spec, RegisteredWordViews.tailWord,
          RegisteredWordViews.headWord_spec]
      rw [h, ih]
      simp

/-- On `pairWords w c`: `w.take c.length`. -/
def takeBits : Prog := fun v => secondWord (iterateWord takeStep (pairWords (pairWords (firstWord v) [])
  (secondWord v)))

theorem takeBits_polyTime : PolyTime takeBits := by
  have hit := iterateWord_polyTime_of_nonexpanding takeStep takeStep_polyTime takeStep_length
  have h := polyTime_comp (g:=secondWord) secondWord_polyTime
    (polyTime_comp (g:=iterateWord takeStep) hit
      (pairWith_polyTime _ _
        (pairWith_polyTime _ _ firstWord_polyTime RegisteredBooleanWords.emptyWord_polyTime)
        secondWord_polyTime))
  exact polyTime_congr (fun v => rfl) h

theorem takeBits_spec (w c : Complexity.Word) : takeBits (pairWords w c)=w.take c.length := by
  simp [takeBits, iter_take]

/-! ### Empty and all-zero tests -/

def isEmptyW (f : Prog) : Prog := combine (fun a _ => !a) (fun w => nonemptyWord (f w))
  (fun w => nonemptyWord (f w))

theorem isEmptyW_polyTime (f : Prog) (hf : PolyTime f) : PolyTime (isEmptyW f) :=
  combine_polyTime _ _ _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime hf)
    (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime hf)

theorem isEmptyW_spec (f : Prog) (w : Complexity.Word) : (isEmptyW f w).headD false=decide (f w=[]) := by
  rw [isEmptyW, combine_spec, nonemptyWord_spec]
  by_cases h : f w=[] <;> simp [h]

theorem value_eq_zero_iff (x : Complexity.Word) : value x=0 ↔ x=List.replicate x.length false := by
  induction x with
  | nil => simp [value]
  | cons b x ih =>
    cases b
    · simp [value, bit, ih, List.replicate_succ, Nat.mul_eq_zero]
    · simp [value, bit, List.replicate_succ]

def allZeroW (f : Prog) : Prog := lessOf f (constWord [true])

theorem allZeroW_polyTime (f : Prog) (hf : PolyTime f) : PolyTime (allZeroW f) :=
  lessOf_polyTime _ _ hf (constWord_polyTime _)

theorem allZeroW_spec (f : Prog) (w : Complexity.Word) :
    (allZeroW f w).headD false=decide (f w=List.replicate (f w).length false) := by
  rw [allZeroW, lessOf_spec, List.headD_cons]
  apply decide_iff_congr
  rw [← value_eq_zero_iff]
  simp [constWord, value, bit]

/-! ### The padded check -/

/-- On `pairWords bits witness`. -/
def vBits : Prog := firstWord
def vWit : Prog := secondWord
def vTriple : Prog := fun v => appendWord (pairWords (firstWord v) (appendWord (pairWords (firstWord v)
  (firstWord v))))

theorem vTriple_polyTime : PolyTime vTriple := by
  have h := polyTime_comp (g:=appendWord) appendWord_polyTime
    (pairWith_polyTime _ _ firstWord_polyTime
      (polyTime_comp (g:=appendWord) appendWord_polyTime
        (pairWith_polyTime _ _ firstWord_polyTime firstWord_polyTime)))
  exact polyTime_congr (fun v => rfl) h

theorem vTriple_length (bits wit : Complexity.Word) :
    (vTriple (pairWords bits wit)).length=3*bits.length := by
  simp [vTriple]; omega

def vEdge (edgeCtr : Prog) : Prog := fun v => edgeCtr (firstWord v)
def vMask (edgeCtr : Prog) : Prog := fun v => takeBits (pairWords (secondWord v) (vEdge edgeCtr v))
def vMaskInput (edgeCtr : Prog) : Prog := fun v => pairWords (firstWord v) (vMask edgeCtr v)

/-- The four literal conditions of `paddedCheck` followed by the mask checker. -/
def paddedPart (front recW edgeCtr : Prog) : Prog :=
  combine (· && ·)
    (combine (· && ·)
      (combine (· && ·)
        (isEmptyW (fun v => dropBits (pairWords (vWit v) (vTriple v))))
        (isEmptyW (fun v => dropBits (pairWords (vTriple v) (vWit v)))))
      (combine (· && ·)
        (isEmptyW (fun v => dropBits (pairWords (vEdge edgeCtr v) (vWit v))))
        (allZeroW (fun v => dropBits (pairWords (vWit v) (vEdge edgeCtr v))))))
    (combine (· && ·) (fun v => front (vMaskInput edgeCtr v))
      (fun v => TreeCheck.checkW (recW (vMaskInput edgeCtr v))))

theorem paddedPart_polyTime (front recW edgeCtr : Prog) (hf : PolyTime front) (hr : PolyTime recW)
    (he : PolyTime edgeCtr) : PolyTime (paddedPart front recW edgeCtr) := by
  have hE : PolyTime (vEdge edgeCtr) := polyTime_comp (g:=edgeCtr) he firstWord_polyTime
  have hM : PolyTime (vMask edgeCtr) :=
    polyTime_comp (g:=takeBits) takeBits_polyTime (pairWith_polyTime _ _ secondWord_polyTime hE)
  have hMI : PolyTime (vMaskInput edgeCtr) := pairWith_polyTime _ _ firstWord_polyTime hM
  have hd : ∀ f g : Prog, PolyTime f → PolyTime g → PolyTime (fun v => dropBits (pairWords (f v) (g v))) :=
    fun f g hf hg => polyTime_comp (g:=dropBits) dropBits_polyTime (pairWith_polyTime f g hf hg)
  exact combine_polyTime _ _ _
    (combine_polyTime _ _ _
      (combine_polyTime _ _ _
        (isEmptyW_polyTime _ (hd _ _ secondWord_polyTime vTriple_polyTime))
        (isEmptyW_polyTime _ (hd _ _ vTriple_polyTime secondWord_polyTime)))
      (combine_polyTime _ _ _
        (isEmptyW_polyTime _ (hd _ _ hE secondWord_polyTime))
        (allZeroW_polyTime _ (hd _ _ secondWord_polyTime hE))))
    (combine_polyTime _ _ _ (polyTime_comp (g:=front) hf hMI)
      (polyTime_comp (g:=TreeCheck.checkW) TreeCheck.checkW_polyTime
        (polyTime_comp (g:=recW) hr hMI)))

/-- The literal side condition of `paddedCheck`, as computed. -/
theorem padded_condition (e T : Nat) (w : Complexity.Word) :
    decide (e≤T ∧ w.length=T ∧ w.drop e=List.replicate (T-e) false)=
      (((decide (w.drop T=[]) && decide ((List.replicate T true).drop w.length=[])) &&
        (decide ((List.replicate e true).drop w.length=[]) &&
          decide (w.drop e=List.replicate (w.drop e).length false)))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.drop_eq_nil_iff, List.length_replicate,
    List.length_drop]
  constructor
  · rintro ⟨h1, h2, h3⟩
    subst h2
    exact ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, h1, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hT : w.length=T := by omega
    subst hT
    exact ⟨h3, rfl, h4⟩

theorem band_right (a b c : Bool) (h : b=c) : (a && b)=(a && c) := by rw [h]

/-! ### The verifier and the conditional assembly lemma -/

def verifierW (parseOk front recW edgeCtr : Prog) : Prog :=
  combine (· && ·) (fun v => parseOk (firstWord v)) (paddedPart front recW edgeCtr)

theorem verifierW_polyTime (parseOk front recW edgeCtr : Prog) (hp : PolyTime parseOk)
    (hf : PolyTime front) (hr : PolyTime recW) (he : PolyTime edgeCtr) :
    PolyTime (verifierW parseOk front recW edgeCtr) :=
  combine_polyTime _ _ _ (polyTime_comp (g:=parseOk) hp firstWord_polyTime)
    (paddedPart_polyTime front recW edgeCtr hf hr he)


theorem verifier_of_stages (parseOk front recW edgeCtr : Prog)
    (hp : PolyTime parseOk) (hf : PolyTime front) (hr : PolyTime recW) (he : PolyTime edgeCtr)
    (hparse : ∀ bits : Complexity.Word,
      (parseOk bits).headD false=(BinaryTarget.parseMesh bits).isSome)
    (hedge : ∀ (bits : Complexity.Word) (m : MaskAdapter.Mesh),
      BinaryTarget.parseMesh bits=some m → (edgeCtr bits).length=m.edges.length)
    (hfront : ∀ (bits : Complexity.Word) (m : MaskAdapter.Mesh) (mask : Complexity.Word),
      BinaryTarget.parseMesh bits=some m →
        (front (pairWords bits mask)).headD false=
          (MaskAdapter.checkMesh m && MaskAdapter.checkRoute m mask (MaskAdapter.traversal m mask)))
    (hrec : ∀ (bits : Complexity.Word) (m : MaskAdapter.Mesh) (mask : Complexity.Word),
      BinaryTarget.parseMesh bits=some m →
      (MaskAdapter.checkMesh m && MaskAdapter.checkRoute m mask (MaskAdapter.traversal m mask))=true →
        ∃ ws, recW (pairWords bits mask)=encodeList ws ∧
          Rel2 RepRecord ws (MaskAdapter.records m (MaskAdapter.traversal m mask))) :
    PolyTime (verifierW parseOk front recW edgeCtr) ∧
    ∀ bits witness : Complexity.Word,
      (verifierW parseOk front recW edgeCtr (pairWords bits witness)).headD false=
        BinaryTarget.acceptsPadded bits witness := by
  refine ⟨verifierW_polyTime parseOk front recW edgeCtr hp hf hr he, ?_⟩
  intro bits witness
  rw [verifierW, combine_spec, firstWord_pair, hparse, List.headD_cons]
  cases hm : BinaryTarget.parseMesh bits with
  | none => simp [BinaryTarget.acceptsPadded, hm]
  | some m =>
    simp only [Option.isSome_some, Bool.true_and, BinaryTarget.acceptsPadded, hm]
    have hE : (vEdge edgeCtr (pairWords bits witness)).length=m.edges.length := by
      simp only [vEdge, firstWord_pair]; exact hedge bits m hm
    have hMI : vMaskInput edgeCtr (pairWords bits witness)=
        pairWords bits (witness.take m.edges.length) := by
      simp only [vMaskInput, vMask, firstWord_pair, secondWord_pair, takeBits_spec, hE]
    rw [paddedPart, combine_spec, combine_spec, combine_spec, combine_spec, combine_spec]
    simp only [List.headD_cons, isEmptyW_spec, allZeroW_spec, dropBits_spec, vWit, secondWord_pair,
      vTriple_length, hE, hMI, hfront bits m _ hm]
    rw [CountingBridge.paddedCheck, padded_condition]
    have hT : (vTriple (pairWords bits witness)).length=3*bits.length := vTriple_length bits witness
    have hdrop2 : decide ((vTriple (pairWords bits witness)).drop witness.length=[])=
        decide ((List.replicate (3*bits.length) true).drop witness.length=[]) := by
      apply decide_iff_congr
      simp only [List.drop_eq_nil_iff, List.length_replicate, hT]
    have hdrop3 : decide ((vEdge edgeCtr (pairWords bits witness)).drop witness.length=[])=
        decide ((List.replicate m.edges.length true).drop witness.length=[]) := by
      apply decide_iff_congr
      simp only [List.drop_eq_nil_iff, List.length_replicate, hE]
    rw [hdrop2, hdrop3]
    apply band_right
    unfold MaskAdapter.check
    by_cases hfr : (MaskAdapter.checkMesh m &&
        MaskAdapter.checkRoute m (witness.take m.edges.length)
          (MaskAdapter.traversal m (witness.take m.edges.length)))=true
    · obtain ⟨ws, hws, hrel⟩ := hrec bits m _ hm hfr
      rw [hws, TreeCheck.checkW_spec ws _ hrel, List.headD_cons]
    · have hfalse : (MaskAdapter.checkMesh m &&
          MaskAdapter.checkRoute m (witness.take m.edges.length)
            (MaskAdapter.traversal m (witness.take m.edges.length)))=false := by
        cases h : (MaskAdapter.checkMesh m &&
          MaskAdapter.checkRoute m (witness.take m.edges.length)
            (MaskAdapter.traversal m (witness.take m.edges.length))) <;> simp_all
      rw [hfalse, Bool.false_and]
      simp only [hfalse, Bool.false_and]

/-- Conditional NP membership of the target from the stage interfaces. -/
theorem target_inNP_of_stages (parseOk front recW edgeCtr : Prog)
    (hp : PolyTime parseOk) (hf : PolyTime front) (hr : PolyTime recW) (he : PolyTime edgeCtr)
    (hparse : ∀ bits : Complexity.Word,
      (parseOk bits).headD false=(BinaryTarget.parseMesh bits).isSome)
    (hedge : ∀ (bits : Complexity.Word) (m : MaskAdapter.Mesh),
      BinaryTarget.parseMesh bits=some m → (edgeCtr bits).length=m.edges.length)
    (hfront : ∀ (bits : Complexity.Word) (m : MaskAdapter.Mesh) (mask : Complexity.Word),
      BinaryTarget.parseMesh bits=some m →
        (front (pairWords bits mask)).headD false=
          (MaskAdapter.checkMesh m && MaskAdapter.checkRoute m mask (MaskAdapter.traversal m mask)))
    (hrec : ∀ (bits : Complexity.Word) (m : MaskAdapter.Mesh) (mask : Complexity.Word),
      BinaryTarget.parseMesh bits=some m →
      (MaskAdapter.checkMesh m && MaskAdapter.checkRoute m mask (MaskAdapter.traversal m mask))=true →
        ∃ ws, recW (pairWords bits mask)=encodeList ws ∧
          Rel2 RepRecord ws (MaskAdapter.records m (MaskAdapter.traversal m mask))) :
    InNP BinaryTarget.language := by
  obtain ⟨hV, hbit⟩ := verifier_of_stages parseOk front recW edgeCtr hp hf hr he hparse hedge hfront hrec
  exact SectionF.TargetMembership.target_inNP _ hV hbit

/-- Conditional #P membership of the target count from the stage interfaces. -/
theorem target_inSharpP_of_stages (parseOk front recW edgeCtr : Prog)
    (hp : PolyTime parseOk) (hf : PolyTime front) (hr : PolyTime recW) (he : PolyTime edgeCtr)
    (hparse : ∀ bits : Complexity.Word,
      (parseOk bits).headD false=(BinaryTarget.parseMesh bits).isSome)
    (hedge : ∀ (bits : Complexity.Word) (m : MaskAdapter.Mesh),
      BinaryTarget.parseMesh bits=some m → (edgeCtr bits).length=m.edges.length)
    (hfront : ∀ (bits : Complexity.Word) (m : MaskAdapter.Mesh) (mask : Complexity.Word),
      BinaryTarget.parseMesh bits=some m →
        (front (pairWords bits mask)).headD false=
          (MaskAdapter.checkMesh m && MaskAdapter.checkRoute m mask (MaskAdapter.traversal m mask)))
    (hrec : ∀ (bits : Complexity.Word) (m : MaskAdapter.Mesh) (mask : Complexity.Word),
      BinaryTarget.parseMesh bits=some m →
      (MaskAdapter.checkMesh m && MaskAdapter.checkRoute m mask (MaskAdapter.traversal m mask))=true →
        ∃ ws, recW (pairWords bits mask)=encodeList ws ∧
          Rel2 RepRecord ws (MaskAdapter.records m (MaskAdapter.traversal m mask))) :
    MachineCounting.InSharpP BinaryTarget.count := by
  obtain ⟨hV, hbit⟩ := verifier_of_stages parseOk front recW edgeCtr hp hf hr he hparse hedge hfront hrec
  exact SectionF.TargetMembership.target_inSharpP _ hV hbit

end ConvexUnfolding.SectionG.PaddedAssembly
