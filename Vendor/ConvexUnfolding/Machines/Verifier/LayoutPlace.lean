module

public import ConvexUnfolding.Machines.Verifier.LayoutScan

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered placement of one face: `spatialRoot` and `placeChild`

Input record format (`RepRecord`): one `DeterministicTreeChecker.FaceRecord` is
`pairWords tri (pairWords area (pairWords parent (pairWords left right)))`
where `tri = pairWords a (pairWords b c)` with spatial points in the format `pairWords x (pairWords y z)` (`SupportingPlaneProgram.RepresentsPoint`),
`area` is an internal rational, and `parent`, `left`, `right` are unary counters
`List.replicate k true` (`left`, `right` have value below 3).

Proved, each program `PolyTime` on every input word:

* `cornerW_rep`, `spatialCornerW_rep`, `remW_spec`: corner selection by a unary
  `Fin 3` label and the inherited `remaining` label.
* `divW_rep`: gated exact division, equal to Lean's `p / q` (also when `q = 0`).
* `rootW_rep`: `rootW` applied to a represented record gives a representation of
  the unchanged `SpatialDevelopmentCertificate.spatialRoot (face) (area)`,
  executing both branches of `flatten3` (the Householder reflection and the
  `n.z = 1` identity branch) and the gated reciprocal of the area.
* `placeW_rep`: on `pairWords parentTriangle record`, a representation of the
  unchanged `CanonicalTreeUnfolding.placeChild parent left right
  (spatialData face area)`, including `positiveDelta`, the side selection of
  `oppositeTip` and both gated divisions by the squared hinge length.

Coordinates are not normalized here and no iteration is performed; see
`LayoutBuild` for the loop, normalization and size guard.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.LayoutPlace

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionE.SignedRationalNormalization (encode signedValue)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.SignedRationalField
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionF.SupportingPlaneProgram
open ConvexUnfolding.SectionG.PairOverlap
open ConvexUnfolding.SectionG.LayoutTools
open ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.RationalArea

/-! ### Record representation -/

def RepSpatial (w : Complexity.Word) (s : SpatialDevelopmentCertificate.SpatialTriangle) : Prop :=
  RepresentsPoint (firstWord w) s.a ∧ RepresentsPoint (firstWord (secondWord w)) s.b ∧
    RepresentsPoint (secondWord (secondWord w)) s.c

def recTri : Prog := firstWord
def recArea : Prog := fun w => firstWord (secondWord w)
def recParent : Prog := fun w => firstWord (secondWord (secondWord w))
def recLeft : Prog := fun w => firstWord (secondWord (secondWord (secondWord w)))
def recRight : Prog := fun w => secondWord (secondWord (secondWord (secondWord w)))

theorem recTri_polyTime : PolyTime recTri := firstWord_polyTime
theorem recArea_polyTime : PolyTime recArea := firstWord_polyTime.comp secondWord_polyTime
theorem recParent_polyTime : PolyTime recParent :=
  firstWord_polyTime.comp (secondWord_polyTime.comp secondWord_polyTime)
theorem recLeft_polyTime : PolyTime recLeft :=
  firstWord_polyTime.comp (secondWord_polyTime.comp (secondWord_polyTime.comp secondWord_polyTime))
theorem recRight_polyTime : PolyTime recRight :=
  secondWord_polyTime.comp (secondWord_polyTime.comp (secondWord_polyTime.comp secondWord_polyTime))

/-- A word represents one inherited face record. -/
def RepRecord (w : Complexity.Word) (r : DeterministicTreeChecker.FaceRecord) : Prop :=
  RepSpatial (recTri w) r.triangle ∧ Represents (recArea w) r.area ∧
    recParent w=List.replicate r.parent true ∧ recLeft w=List.replicate r.left.val true ∧
    recRight w=List.replicate r.right.val true

/-- The record format, built from its fields. -/
def recordWord (tri area parent left right : Complexity.Word) : Complexity.Word :=
  pairWords tri (pairWords area (pairWords parent (pairWords left right)))

theorem recordWord_rep (tri area : Complexity.Word) (r : DeterministicTreeChecker.FaceRecord)
    (ht : RepSpatial tri r.triangle) (ha : Represents area r.area) :
    RepRecord (recordWord tri area (List.replicate r.parent true) (List.replicate r.left.val true)
      (List.replicate r.right.val true)) r := by
  unfold RepRecord
  simp only [recordWord, recTri, recArea, recParent, recLeft, recRight, firstWord_pair,
    secondWord_pair, and_true]
  exact ⟨ht, ha⟩

/-! ### Unary `Fin 3` selection -/

def isPos (k : Prog) : Prog := fun w => nonemptyWord (k w)
def isTwo (k : Prog) : Prog := fun w => nonemptyWord (RegisteredWordViews.tailWord (k w))

theorem isPos_polyTime (k : Prog) (hk : PolyTime k) : PolyTime (isPos k) :=
  polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime hk
theorem isTwo_polyTime (k : Prog) (hk : PolyTime k) : PolyTime (isTwo k) :=
  polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime
    (polyTime_comp (g:=RegisteredWordViews.tailWord) RegisteredWordViews.tailWord_polyTime hk)

theorem fin3_cases (i : Fin 3) : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega

theorem isPos_spec (k : Prog) (w : Complexity.Word) (n : Nat) (h : k w=List.replicate n true) :
    isPos k w=[decide (0<n)] := by
  rw [isPos, h, nonemptyWord_spec]
  cases n <;> simp [List.replicate_succ]

theorem isTwo_spec (k : Prog) (w : Complexity.Word) (n : Nat) (h : k w=List.replicate n true) :
    isTwo k w=[decide (1<n)] := by
  rw [isTwo, h, nonemptyWord_spec]
  rcases n with _ | _ | n <;> simp [List.replicate_succ, RegisteredWordViews.tailWord]

/-- Select `A`, `B` or `C` by the unary label `k` with value `0`, `1`, `2`. -/
def selW (k A B C : Prog) : Prog := condWord (isPos k) (condWord (isTwo k) C B) A

theorem selW_polyTime (k A B C : Prog) (hk : PolyTime k) (hA : PolyTime A) (hB : PolyTime B)
    (hC : PolyTime C) : PolyTime (selW k A B C) :=
  condWord_polyTime _ _ _ (isPos_polyTime k hk)
    (condWord_polyTime _ _ _ (isTwo_polyTime k hk) hC hB) hA

theorem selW_spec (k A B C : Prog) (w : Complexity.Word) (i : Fin 3)
    (h : k w=List.replicate i.val true) :
    selW k A B C w=if i.val=0 then A w else if i.val=1 then B w else C w := by
  rw [selW, condWord_spec, condWord_spec, isPos_spec k w _ h, isTwo_spec k w _ h]
  rcases fin3_cases i with hi | hi | hi <;> simp [hi]

def cornerW (T k : Prog) : Prog := selW k (cA T) (cB T) (cC T)

theorem cornerW_polyTime (T k : Prog) (hT : PolyTime T) (hk : PolyTime k) :
    PolyTime (cornerW T k) :=
  selW_polyTime _ _ _ _ hk (cA_polyTime T hT) (cB_polyTime T hT) (cC_polyTime T hT)

theorem cornerW_rep {T k : Prog} {w : Complexity.Word} {t : Triangle Rat} {i : Fin 3}
    (ht : RepTri (T w) t) (hk : k w=List.replicate i.val true) :
    RepPt (cornerW T k w) (RationalTreeDevelopment.corner t i) := by
  rw [cornerW, selW_spec _ _ _ _ w i hk]
  unfold RationalTreeDevelopment.corner
  rcases fin3_cases i with hi | hi | hi <;> simp only [hi] <;> simp
  · exact ht.1
  · exact ht.2.1
  · exact ht.2.2

def spatialCornerW (S k : Prog) : Prog := selW k (cA S) (cB S) (cC S)

theorem spatialCornerW_rep {S k : Prog} {w : Complexity.Word}
    {s : SpatialDevelopmentCertificate.SpatialTriangle} {i : Fin 3}
    (hs : RepSpatial (S w) s) (hk : k w=List.replicate i.val true) :
    RepresentsPoint (spatialCornerW S k w) (ConnectedDevelopment.spatialCorner s i) := by
  rw [spatialCornerW, selW_spec _ _ _ _ w i hk]
  unfold ConnectedDevelopment.spatialCorner
  rcases fin3_cases i with hi | hi | hi <;> simp only [hi] <;> simp
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2

/-- The unary word of `remaining l r`. -/
def remW (l r : Prog) : Prog :=
  condWord (combine (· && ·) (isPos l) (isPos r)) (constWord [])
    (condWord (combine (· && ·)
        (combine (fun a b => !(a && !b)) (isPos l) (isTwo l))
        (combine (fun a b => !(a && !b)) (isPos r) (isTwo r)))
      (constWord [true]) (constWord [true, true]))

theorem remW_polyTime (l r : Prog) (hl : PolyTime l) (hr : PolyTime r) : PolyTime (remW l r) :=
  condWord_polyTime _ _ _ (combine_polyTime _ _ _ (isPos_polyTime l hl) (isPos_polyTime r hr))
    (constWord_polyTime _)
    (condWord_polyTime _ _ _
      (combine_polyTime _ _ _
        (combine_polyTime _ _ _ (isPos_polyTime l hl) (isTwo_polyTime l hl))
        (combine_polyTime _ _ _ (isPos_polyTime r hr) (isTwo_polyTime r hr)))
      (constWord_polyTime _) (constWord_polyTime _))

theorem remW_spec (l r : Prog) (w : Complexity.Word) (i j : Fin 3)
    (hl : l w=List.replicate i.val true) (hr : r w=List.replicate j.val true) :
    remW l r w=List.replicate (CanonicalTreeUnfolding.remaining i j).val true := by
  rw [remW, condWord_spec, condWord_spec, combine_spec, combine_spec, combine_spec, combine_spec,
    isPos_spec l w _ hl, isPos_spec r w _ hr, isTwo_spec l w _ hl, isTwo_spec r w _ hr]
  unfold CanonicalTreeUnfolding.remaining
  rcases fin3_cases i with hi | hi | hi <;> rcases fin3_cases j with hj | hj | hj <;>
    simp [hi, hj, Fin.ext_iff, constWord]

/-! ### Scalar helpers -/

theorem represents_neg {x : Complexity.Word} {q : Rat} (hx : Represents x q) :
    Represents (ratNeg x) (-q) := by
  obtain ⟨s, n, d, rfl, hd, rfl⟩ := hx
  exact ⟨!s, n, d, ratNeg_encode s n d, hd, ratNeg_value s n d⟩

def qneg (f : Prog) : Prog := fun w => ratNeg (f w)

theorem qneg_polyTime (f : Prog) (hf : PolyTime f) : PolyTime (qneg f) :=
  polyTime_comp (g:=ratNeg) ratNeg_polyTime hf

theorem qneg_represents {f : Prog} {w : Complexity.Word} {q : Rat} (h : Represents (f w) q) :
    Represents (qneg f w) (-q) := represents_neg h

theorem value_ne_zero_of_signed {t : Bool} {m e : Complexity.Word}
    (h : signedValue t m e≠0) : 0<value m := by
  apply Nat.pos_of_ne_zero
  intro hm
  apply h
  cases t <;> simp [signedValue, hm]

/-- Exact division with the convention `p / 0 = 0` of Lean's rationals. -/
def divW (f g : Prog) : Prog :=
  condWord (nonzero g) (fun w => ratDiv (pairWith f g w)) zeroW

theorem divW_polyTime (f g : Prog) (hf : PolyTime f) (hg : PolyTime g) : PolyTime (divW f g) :=
  condWord_polyTime _ _ _ (nonzero_polyTime g hg)
    (polyTime_comp (g:=ratDiv) ratDiv_polyTime (pairWith_polyTime f g hf hg)) zeroW_polyTime

theorem divW_rep {f g : Prog} {w : Complexity.Word} {p q : Rat}
    (hf : Represents (f w) p) (hg : Represents (g w) q) : Represents (divW f g w) (p/q) := by
  rw [divW, condWord_spec, nonzero_spec hg]
  by_cases hq : q=0
  · subst hq
    simp only [ne_eq, not_true_eq_false, decide_false, List.headD_cons, Bool.false_eq_true,
      ite_false]
    rw [Rat.div_def, Rat.inv_zero, Rat.mul_zero]
    exact represents_zero
  · simp only [ne_eq, hq, not_false_eq_true, decide_true, List.headD_cons, ite_true, pairWith]
    obtain ⟨s, n, d, hfw, hd, rfl⟩ := hf
    obtain ⟨t, m, e, hgw, he, rfl⟩ := hg
    rw [hfw, hgw, ratDiv_encode]
    exact ⟨_, _, _, rfl, ratDiv_denominator_pos d m hd (value_ne_zero_of_signed hq),
      ratDiv_value s t n d m e⟩

def oneQ : Complexity.Word := encode false [true] [true]
def twoQ : Complexity.Word := encode false [false, true] [true]
def zeroQ : Complexity.Word := encode false [] [true]

theorem oneQ_rep : Represents oneQ 1 :=
  ⟨false, [true], [true], rfl, by decide, by simp [signedValue, value, bit]; rfl⟩
theorem twoQ_rep : Represents twoQ 2 :=
  ⟨false, [false, true], [true], rfl, by decide, by simp [signedValue, value, bit]; rfl⟩

/-! ### Planar vector programs -/

def addP (u v : Prog) : Prog := pairWith (qadd (fstP u) (fstP v)) (qadd (sndP u) (sndP v))
def subP (u v : Prog) : Prog := pairWith (qsub (fstP u) (fstP v)) (qsub (sndP u) (sndP v))
def sqP (u : Prog) : Prog := qadd (qmul (fstP u) (fstP u)) (qmul (sndP u) (sndP u))
def hingeP (u x y : Prog) : Prog :=
  pairWith (qsub (qmul x (fstP u)) (qmul y (sndP u))) (qadd (qmul x (sndP u)) (qmul y (fstP u)))

theorem addP_polyTime (u v : Prog) (hu : PolyTime u) (hv : PolyTime v) : PolyTime (addP u v) :=
  pairWith_polyTime _ _ (qadd_polyTime _ _ (fstP_polyTime u hu) (fstP_polyTime v hv))
    (qadd_polyTime _ _ (sndP_polyTime u hu) (sndP_polyTime v hv))
theorem subP_polyTime (u v : Prog) (hu : PolyTime u) (hv : PolyTime v) : PolyTime (subP u v) :=
  pairWith_polyTime _ _ (qsub_polyTime _ _ (fstP_polyTime u hu) (fstP_polyTime v hv))
    (qsub_polyTime _ _ (sndP_polyTime u hu) (sndP_polyTime v hv))
theorem sqP_polyTime (u : Prog) (hu : PolyTime u) : PolyTime (sqP u) :=
  qadd_polyTime _ _ (qmul_polyTime _ _ (fstP_polyTime u hu) (fstP_polyTime u hu))
    (qmul_polyTime _ _ (sndP_polyTime u hu) (sndP_polyTime u hu))
theorem hingeP_polyTime (u x y : Prog) (hu : PolyTime u) (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime (hingeP u x y) :=
  pairWith_polyTime _ _
    (qsub_polyTime _ _ (qmul_polyTime _ _ hx (fstP_polyTime u hu))
      (qmul_polyTime _ _ hy (sndP_polyTime u hu)))
    (qadd_polyTime _ _ (qmul_polyTime _ _ hx (sndP_polyTime u hu))
      (qmul_polyTime _ _ hy (fstP_polyTime u hu)))

theorem RepPt.mk {w : Complexity.Word} {x y : Rat} (hx : Represents (firstWord w) x)
    (hy : Represents (secondWord w) y) : RepPt w (x, y) := ⟨hx, hy⟩

theorem addP_rep {u v : Prog} {w : Complexity.Word} {U V : Point Rat}
    (hu : RepPt (u w) U) (hv : RepPt (v w) V) : RepPt (addP u v w) (PlaneRigidity.add U V) := by
  simp only [addP, RepPt, pairWith, firstWord_pair, secondWord_pair]
  exact ⟨qadd_represents hu.1 hv.1, qadd_represents hu.2 hv.2⟩

theorem subP_rep {u v : Prog} {w : Complexity.Word} {U V : Point Rat}
    (hu : RepPt (u w) U) (hv : RepPt (v w) V) : RepPt (subP u v w) (PlaneRigidity.sub U V) := by
  simp only [subP, RepPt, pairWith, firstWord_pair, secondWord_pair]
  exact ⟨qsub_represents hu.1 hv.1, qsub_represents hu.2 hv.2⟩

theorem sqP_rep {u : Prog} {w : Complexity.Word} {U : Point Rat}
    (hu : RepPt (u w) U) : Represents (sqP u w) (PlaneRigidity.sq U) :=
  qadd_represents (qmul_represents hu.1 hu.1) (qmul_represents hu.2 hu.2)

theorem hingeP_rep {u x y : Prog} {w : Complexity.Word} {U : Point Rat} {X Y : Rat}
    (hu : RepPt (u w) U) (hx : Represents (x w) X) (hy : Represents (y w) Y) :
    RepPt (hingeP u x y w) (PlaneRigidity.hinge U X Y) := by
  simp only [hingeP, RepPt, pairWith, firstWord_pair, secondWord_pair]
  exact ⟨qsub_represents (qmul_represents hx hu.1) (qmul_represents hy hu.2),
    qadd_represents (qmul_represents hx hu.2) (qmul_represents hy hu.1)⟩

/-! ### `placeChild` -/

/-- `positiveDelta`. -/
def posDeltaW (d : Prog) : Prog := condWord (zeroLess d) d (qneg d)

theorem posDeltaW_polyTime (d : Prog) (hd : PolyTime d) : PolyTime (posDeltaW d) :=
  condWord_polyTime _ _ _ (zeroLess_polyTime d hd) hd (qneg_polyTime d hd)

theorem posDeltaW_rep {d : Prog} {w : Complexity.Word} {D : Rat} (h : Represents (d w) D) :
    Represents (posDeltaW d w) (CanonicalTreeUnfolding.positiveDelta D) := by
  rw [posDeltaW, condWord_spec, zeroLess_spec h]
  unfold CanonicalTreeUnfolding.positiveDelta
  by_cases hD : 0<D
  · simp only [hD, decide_true, List.headD_cons, ite_true]; exact h
  · simp only [hD, decide_false, List.headD_cons, Bool.false_eq_true, ite_false]
    exact qneg_represents h

/-- `oppositeTip a b p g δ`. -/
def tipW (a b p g δ : Prog) : Prog :=
  addP a (hingeP (subP b a) (divW g (sqP (subP b a)))
    (divW (condWord (zeroLess (orientW a b p)) (qneg δ) δ) (sqP (subP b a))))

theorem tipW_polyTime (a b p g δ : Prog) (ha : PolyTime a) (hb : PolyTime b) (hp : PolyTime p)
    (hg : PolyTime g) (hδ : PolyTime δ) : PolyTime (tipW a b p g δ) :=
  addP_polyTime _ _ ha
    (hingeP_polyTime _ _ _ (subP_polyTime _ _ hb ha)
      (divW_polyTime _ _ hg (sqP_polyTime _ (subP_polyTime _ _ hb ha)))
      (divW_polyTime _ _
        (condWord_polyTime _ _ _ (zeroLess_polyTime _ (orientW_polyTime _ _ _ ha hb hp))
          (qneg_polyTime δ hδ) hδ)
        (sqP_polyTime _ (subP_polyTime _ _ hb ha))))

theorem tipW_rep {a b p g δ : Prog} {w : Complexity.Word} {A B P : Point Rat} {G D : Rat}
    (ha : RepPt (a w) A) (hb : RepPt (b w) B) (hp : RepPt (p w) P)
    (hg : Represents (g w) G) (hδ : Represents (δ w) D) :
    RepPt (tipW a b p g δ w) (CanonicalTreeUnfolding.oppositeTip A B P G D) := by
  have hu := subP_rep hb ha
  have hs := sqP_rep hu
  have hsel : Represents (condWord (zeroLess (orientW a b p)) (qneg δ) δ w)
      (if 0<orient A B P then -D else D) := by
    rw [condWord_spec, zeroLess_spec (orientW_rep ha hb hp)]
    by_cases ho : 0<orient A B P
    · simp only [ho, decide_true, List.headD_cons, ite_true]; exact qneg_represents hδ
    · simp only [ho, decide_false, List.headD_cons, Bool.false_eq_true, ite_false]; exact hδ
  exact addP_rep ha (hingeP_rep hu (divW_rep hg hs) (divW_rep hsel hs))

/-- On `pairWords parentTriangle record`: the placed child triangle. -/
def placeA : Prog := cornerW firstWord (fun w => recLeft (secondWord w))
def placeB : Prog := cornerW firstWord (fun w => recRight (secondWord w))
def placeP : Prog :=
  cornerW firstWord (remW (fun w => recLeft (secondWord w)) (fun w => recRight (secondWord w)))
def placeG : Prog :=
  vdot (vsub (cB (fun w => recTri (secondWord w))) (cA (fun w => recTri (secondWord w))))
    (vsub (cC (fun w => recTri (secondWord w))) (cA (fun w => recTri (secondWord w))))
def placeD : Prog := posDeltaW (fun w => recArea (secondWord w))

def placeW : Prog :=
  pairWith placeA (pairWith placeB (tipW placeA placeB placeP placeG placeD))

theorem recSecond_polyTime (f : Prog) (hf : PolyTime f) : PolyTime (fun w => f (secondWord w)) :=
  polyTime_comp (g:=f) hf secondWord_polyTime

theorem placeA_polyTime : PolyTime placeA :=
  cornerW_polyTime _ _ firstWord_polyTime (recSecond_polyTime _ recLeft_polyTime)
theorem placeB_polyTime : PolyTime placeB :=
  cornerW_polyTime _ _ firstWord_polyTime (recSecond_polyTime _ recRight_polyTime)
theorem placeP_polyTime : PolyTime placeP :=
  cornerW_polyTime _ _ firstWord_polyTime
    (remW_polyTime _ _ (recSecond_polyTime _ recLeft_polyTime)
      (recSecond_polyTime _ recRight_polyTime))
theorem placeG_polyTime : PolyTime placeG := by
  have ht := recSecond_polyTime _ recTri_polyTime
  exact vdot_polyTime _ _ (vsub_polyTime _ _ (cB_polyTime _ ht) (cA_polyTime _ ht))
    (vsub_polyTime _ _ (cC_polyTime _ ht) (cA_polyTime _ ht))
theorem placeD_polyTime : PolyTime placeD :=
  posDeltaW_polyTime _ (recSecond_polyTime _ recArea_polyTime)

theorem placeW_polyTime : PolyTime placeW :=
  pairWith_polyTime _ _ placeA_polyTime
    (pairWith_polyTime _ _ placeB_polyTime
      (tipW_polyTime _ _ _ _ _ placeA_polyTime placeB_polyTime placeP_polyTime placeG_polyTime
        placeD_polyTime))

/-- Exact placement of one child from a represented parent and record. -/
theorem placeW_rep (pW rW : Complexity.Word) (t : Triangle Rat)
    (r : DeterministicTreeChecker.FaceRecord) (ht : RepTri pW t) (hr : RepRecord rW r) :
    RepTri (placeW (pairWords pW rW))
      (CanonicalTreeUnfolding.placeChild t r.left r.right
        (SpatialDevelopmentCertificate.spatialData r.triangle r.area)) := by
  have ht' : RepTri (firstWord (pairWords pW rW)) t := by rw [firstWord_pair]; exact ht
  have hl : (fun w => recLeft (secondWord w)) (pairWords pW rW)=List.replicate r.left.val true := by
    simp only [secondWord_pair]; exact hr.2.2.2.1
  have hrr : (fun w => recRight (secondWord w)) (pairWords pW rW)=
      List.replicate r.right.val true := by
    simp only [secondWord_pair]; exact hr.2.2.2.2
  have hA : RepPt (placeA (pairWords pW rW)) (RationalTreeDevelopment.corner t r.left) :=
    cornerW_rep ht' hl
  have hB : RepPt (placeB (pairWords pW rW)) (RationalTreeDevelopment.corner t r.right) :=
    cornerW_rep ht' hrr
  have hP : RepPt (placeP (pairWords pW rW))
      (RationalTreeDevelopment.corner t (CanonicalTreeUnfolding.remaining r.left r.right)) :=
    cornerW_rep ht' (remW_spec _ _ _ r.left r.right hl hrr)
  have hs : RepSpatial ((fun w => recTri (secondWord w)) (pairWords pW rW)) r.triangle := by
    simp only [secondWord_pair]; exact hr.1
  have hG : Represents (placeG (pairWords pW rW))
      (dot3 (SpatialDevelopmentCertificate.sideU r.triangle)
        (SpatialDevelopmentCertificate.sideV r.triangle)) :=
    vdot_represents (vsub_represents hs.2.1 hs.1) (vsub_represents hs.2.2 hs.1)
  have hD : Represents (placeD (pairWords pW rW))
      (CanonicalTreeUnfolding.positiveDelta r.area) := by
    apply posDeltaW_rep
    simp only [secondWord_pair]; exact hr.2.1
  have hT := tipW_rep hA hB hP hG hD
  simp only [RepTri, placeW, pairWith, firstWord_pair, secondWord_pair]
  exact ⟨hA, hB, hT⟩

/-! ### `spatialRoot` -/

def scaleW (a v : Prog) : Prog := mk3 (qmul a (px v)) (qmul a (py v)) (qmul a (pz v))

theorem scaleW_polyTime (a v : Prog) (ha : PolyTime a) (hv : PolyTime v) : PolyTime (scaleW a v) :=
  mk3_polyTime _ _ _ (qmul_polyTime _ _ ha (px_polyTime v hv))
    (qmul_polyTime _ _ ha (py_polyTime v hv)) (qmul_polyTime _ _ ha (pz_polyTime v hv))

theorem scaleW_rep {a v : Prog} {w : Complexity.Word} {A : Rat} {V : Q3}
    (ha : Represents (a w) A) (hv : RepresentsPoint (v w) V) :
    RepresentsPoint (scaleW a v w) (scale3 A V) :=
  mk3_represents (p:=scale3 A V) (qmul_represents ha hv.1) (qmul_represents ha hv.2.1)
    (qmul_represents ha hv.2.2)

def axisQ : Complexity.Word := pairWords zeroQ (pairWords zeroQ oneQ)

theorem axisQ_rep : RepresentsPoint axisQ axis3 := by
  simp only [RepresentsPoint, axisQ, firstWord_pair, secondWord_pair]
  exact ⟨represents_zero, represents_zero, oneQ_rep⟩

/-- `reflect3 w v = sub3 v (scale3 (2 * dot3 w v / sq3 w) w)`. -/
def reflW (u v : Prog) : Prog :=
  vsub v (scaleW (divW (qmul (constWord twoQ) (vdot u v)) (vdot u u)) u)

theorem reflW_polyTime (u v : Prog) (hu : PolyTime u) (hv : PolyTime v) : PolyTime (reflW u v) :=
  vsub_polyTime _ _ hv
    (scaleW_polyTime _ _
      (divW_polyTime _ _ (qmul_polyTime _ _ (constWord_polyTime _) (vdot_polyTime _ _ hu hv))
        (vdot_polyTime _ _ hu hu)) hu)

theorem reflW_rep {u v : Prog} {w : Complexity.Word} {U V : Q3}
    (hu : RepresentsPoint (u w) U) (hv : RepresentsPoint (v w) V) :
    RepresentsPoint (reflW u v w) (reflect3 U V) :=
  vsub_represents hv (scaleW_rep (divW_rep (qmul_represents (f:=constWord twoQ) twoQ_rep
    (vdot_represents hu hv)) (vdot_represents hu hu)) hu)

/-- `flatten3 n v`. -/
def flatW (n v : Prog) : Prog :=
  condWord (eqW (pz n) (constWord oneQ)) v (reflW (vsub n (constWord axisQ)) v)

theorem flatW_polyTime (n v : Prog) (hn : PolyTime n) (hv : PolyTime v) : PolyTime (flatW n v) :=
  condWord_polyTime _ _ _ (eqW_polyTime _ _ (pz_polyTime n hn) (constWord_polyTime _)) hv
    (reflW_polyTime _ _ (vsub_polyTime _ _ hn (constWord_polyTime _)) hv)

theorem flatW_rep {n v : Prog} {w : Complexity.Word} {N V : Q3}
    (hn : RepresentsPoint (n w) N) (hv : RepresentsPoint (v w) V) :
    RepresentsPoint (flatW n v w) (flatten3 N V) := by
  rw [flatW, condWord_spec, eqW_spec (f:=pz n) (g:=constWord oneQ) hn.2.2 oneQ_rep]
  unfold flatten3
  by_cases hz : N.z=1
  · simp only [hz, decide_true, List.headD_cons, ite_true]; exact hv
  · simp only [hz, decide_false, List.headD_cons, Bool.false_eq_true, ite_false]
    exact reflW_rep (vsub_represents (g:=constWord axisQ) hn axisQ_rep) hv

/-- On a record: the root triangle `spatialRoot face area`. -/
def rootU : Prog := vsub (cB recTri) (cA recTri)
def rootV : Prog := vsub (cC recTri) (cA recTri)
def rootN : Prog := scaleW (divW (constWord oneQ) recArea) (vcross rootU rootV)
def zeroPtQ : Complexity.Word := pairWords zeroQ zeroQ

def rootW : Prog :=
  pairWith (constWord zeroPtQ)
    (pairWith (pairWith (px (flatW rootN rootU)) (py (flatW rootN rootU)))
      (pairWith (px (flatW rootN rootV)) (py (flatW rootN rootV))))

theorem rootW_polyTime : PolyTime rootW := by
  have hU : PolyTime rootU :=
    vsub_polyTime _ _ (cB_polyTime _ recTri_polyTime) (cA_polyTime _ recTri_polyTime)
  have hV : PolyTime rootV :=
    vsub_polyTime _ _ (cC_polyTime _ recTri_polyTime) (cA_polyTime _ recTri_polyTime)
  have hN : PolyTime rootN :=
    scaleW_polyTime _ _ (divW_polyTime _ _ (constWord_polyTime _) recArea_polyTime)
      (vcross_polyTime _ _ hU hV)
  have hFU := flatW_polyTime _ _ hN hU
  have hFV := flatW_polyTime _ _ hN hV
  exact pairWith_polyTime _ _ (constWord_polyTime _)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ (px_polyTime _ hFU) (py_polyTime _ hFU))
      (pairWith_polyTime _ _ (px_polyTime _ hFV) (py_polyTime _ hFV)))

theorem rootW_rep (rW : Complexity.Word) (r : DeterministicTreeChecker.FaceRecord)
    (hr : RepRecord rW r) :
    RepTri (rootW rW) (SpatialDevelopmentCertificate.spatialRoot r.triangle r.area) := by
  have hs : RepSpatial (recTri rW) r.triangle := hr.1
  have hU : RepresentsPoint (rootU rW) (SpatialDevelopmentCertificate.sideU r.triangle) :=
    vsub_represents hs.2.1 hs.1
  have hV : RepresentsPoint (rootV rW) (SpatialDevelopmentCertificate.sideV r.triangle) :=
    vsub_represents hs.2.2 hs.1
  have hN : RepresentsPoint (rootN rW)
      (rationalNormal (SpatialDevelopmentCertificate.sideU r.triangle)
        (SpatialDevelopmentCertificate.sideV r.triangle) r.area) :=
    scaleW_rep (divW_rep (f:=constWord oneQ) oneQ_rep hr.2.1) (vcross_represents hU hV)
  have hFU := flatW_rep hN hU
  have hFV := flatW_rep hN hV
  simp only [RepTri, RepPt, rootW, pairWith, constWord, zeroPtQ, firstWord_pair, secondWord_pair]
  exact ⟨⟨represents_zero, represents_zero⟩, ⟨hFU.1, hFU.2.1⟩, ⟨hFV.1, hFV.2.1⟩⟩

end ConvexUnfolding.SectionG.LayoutPlace
