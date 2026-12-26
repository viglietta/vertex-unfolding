module

public import ConvexUnfolding.Machines.SignedRationalField
public import ConvexUnfolding.Machines.RegisteredListFold
public import ConvexUnfolding.Input.BinaryTargetValidation

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Registered rational vector programs and the exact supporting-triple test of
the unchanged target. Points are triples of internal signed rationals. The
normal, the signed plane values and all comparisons are compositions of the
registered field operations; the scan over the vertex list is the registered
context-carrying fold. On represented inputs the single output bit equals
the original `BinaryTarget.supporting vs f`, including its nondegeneracy
conjunct and both orientations.

This is one inner predicate of hull validation. Label lookup, candidate
enumeration, conversion from the CUN record stream, sorting, edges, the
traversal and the overlap classifier are not implemented here, and no
machine for `acceptsPadded` is asserted.
-/

@[expose] public section
namespace ConvexUnfolding.SectionF.SupportingPlaneProgram

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionE.SignedRationalNormalization (encode signedValue)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.SignedRationalField
open ConvexUnfolding.SectionF.RegisteredListFold

/-- A word is a valid internal signed rational with the stated value. -/
def Represents (x : Complexity.Word) (q : Rat) : Prop :=
  ∃(s : Bool) (n d : Complexity.Word), x=encode s n d ∧ 0<value d ∧ signedValue s n d=q

theorem Represents.add {x y : Complexity.Word} {p q : Rat} (hx : Represents x p)
    (hy : Represents y q) : Represents (ratAdd (pairWords x y)) (p+q) := by
  obtain ⟨s,n,d,rfl,hd,rfl⟩ := hx
  obtain ⟨t,m,e,rfl,he,rfl⟩ := hy
  rw [ratAdd_encode]
  exact ⟨_,_,_,rfl,ratMul_denominator_pos d e hd he,ratAdd_value s t n d m e hd he⟩

theorem Represents.sub {x y : Complexity.Word} {p q : Rat} (hx : Represents x p)
    (hy : Represents y q) : Represents (ratSub (pairWords x y)) (p-q) := by
  obtain ⟨s,n,d,rfl,hd,rfl⟩ := hx
  obtain ⟨t,m,e,rfl,he,rfl⟩ := hy
  rw [ratSub_encode]
  exact ⟨_,_,_,rfl,ratMul_denominator_pos d e hd he,ratSub_value s t n d m e hd he⟩

theorem Represents.mul {x y : Complexity.Word} {p q : Rat} (hx : Represents x p)
    (hy : Represents y q) : Represents (ratMul (pairWords x y)) (p*q) := by
  obtain ⟨s,n,d,rfl,hd,rfl⟩ := hx
  obtain ⟨t,m,e,rfl,he,rfl⟩ := hy
  rw [ratMul_encode]
  exact ⟨_,_,_,rfl,ratMul_denominator_pos d e hd he,ratMul_value s t n d m e⟩

theorem one_positive : 0<value [true] := by decide

theorem zero_value : signedValue false [] [true]=0 := by
  simp [signedValue,value]

theorem represents_zero : Represents (encode false [] [true]) 0 :=
  ⟨false,[],[true],rfl,one_positive,zero_value⟩

/-- Exact order bit of two represented rationals. -/
theorem Represents.less {x y : Complexity.Word} {p q : Rat} (hx : Represents x p)
    (hy : Represents y q) :
    SignedRationalComparison.comparisonWord (pairWords x y)=[decide (p<q)] := by
  obtain ⟨s,n,d,rfl,hd,rfl⟩ := hx
  obtain ⟨t,m,e,rfl,he,rfl⟩ := hy
  exact SignedRationalComparison.comparisonWord_rat s t n d m e hd he

/-! ### Scalar combinators -/

def qadd (f g : Complexity.Word → Complexity.Word) (w : Complexity.Word) := ratAdd (pairWith f g w)
def qsub (f g : Complexity.Word → Complexity.Word) (w : Complexity.Word) := ratSub (pairWith f g w)
def qmul (f g : Complexity.Word → Complexity.Word) (w : Complexity.Word) := ratMul (pairWith f g w)

theorem qadd_polyTime (f g : Complexity.Word → Complexity.Word) (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime (qadd f g) :=
  polyTime_comp (g:=ratAdd) ratAdd_polyTime (pairWith_polyTime f g hf hg)
theorem qsub_polyTime (f g : Complexity.Word → Complexity.Word) (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime (qsub f g) :=
  polyTime_comp (g:=ratSub) ratSub_polyTime (pairWith_polyTime f g hf hg)
theorem qmul_polyTime (f g : Complexity.Word → Complexity.Word) (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime (qmul f g) :=
  polyTime_comp (g:=ratMul) ratMul_polyTime (pairWith_polyTime f g hf hg)

theorem qadd_represents {f g : Complexity.Word → Complexity.Word} {w : Complexity.Word}
    {p q : Rat} (hf : Represents (f w) p) (hg : Represents (g w) q) :
    Represents (qadd f g w) (p+q) := hf.add hg
theorem qsub_represents {f g : Complexity.Word → Complexity.Word} {w : Complexity.Word}
    {p q : Rat} (hf : Represents (f w) p) (hg : Represents (g w) q) :
    Represents (qsub f g w) (p-q) := hf.sub hg
theorem qmul_represents {f g : Complexity.Word → Complexity.Word} {w : Complexity.Word}
    {p q : Rat} (hf : Represents (f w) p) (hg : Represents (g w) q) :
    Represents (qmul f g w) (p*q) := hf.mul hg

/-! ### Sign tests against the registered constant zero -/

def zeroW : Complexity.Word → Complexity.Word := constWord (encode false [] [true])
def lessZero (f : Complexity.Word → Complexity.Word) (w : Complexity.Word) :=
  SignedRationalComparison.comparisonWord (pairWith f zeroW w)
def zeroLess (f : Complexity.Word → Complexity.Word) (w : Complexity.Word) :=
  SignedRationalComparison.comparisonWord (pairWith zeroW f w)
def nonneg (f : Complexity.Word → Complexity.Word) := combine (fun a _ => !a) (lessZero f) (lessZero f)
def nonpos (f : Complexity.Word → Complexity.Word) := combine (fun a _ => !a) (zeroLess f) (zeroLess f)
def nonzero (f : Complexity.Word → Complexity.Word) := combine (· || ·) (lessZero f) (zeroLess f)

theorem zeroW_polyTime : PolyTime zeroW := constWord_polyTime _
theorem lessZero_polyTime (f : Complexity.Word → Complexity.Word) (hf : PolyTime f) :
    PolyTime (lessZero f) :=
  polyTime_comp (g:=SignedRationalComparison.comparisonWord)
    SignedRationalComparison.comparisonWord_polyTime (pairWith_polyTime f zeroW hf zeroW_polyTime)
theorem zeroLess_polyTime (f : Complexity.Word → Complexity.Word) (hf : PolyTime f) :
    PolyTime (zeroLess f) :=
  polyTime_comp (g:=SignedRationalComparison.comparisonWord)
    SignedRationalComparison.comparisonWord_polyTime (pairWith_polyTime zeroW f zeroW_polyTime hf)
theorem nonneg_polyTime (f : Complexity.Word → Complexity.Word) (hf : PolyTime f) :
    PolyTime (nonneg f) := combine_polyTime _ _ _ (lessZero_polyTime f hf) (lessZero_polyTime f hf)
theorem nonpos_polyTime (f : Complexity.Word → Complexity.Word) (hf : PolyTime f) :
    PolyTime (nonpos f) := combine_polyTime _ _ _ (zeroLess_polyTime f hf) (zeroLess_polyTime f hf)
theorem nonzero_polyTime (f : Complexity.Word → Complexity.Word) (hf : PolyTime f) :
    PolyTime (nonzero f) := combine_polyTime _ _ _ (lessZero_polyTime f hf) (zeroLess_polyTime f hf)

theorem lessZero_spec {f : Complexity.Word → Complexity.Word} {w : Complexity.Word} {q : Rat}
    (hf : Represents (f w) q) : lessZero f w=[decide (q<0)] :=
  Represents.less hf represents_zero
theorem zeroLess_spec {f : Complexity.Word → Complexity.Word} {w : Complexity.Word} {q : Rat}
    (hf : Represents (f w) q) : zeroLess f w=[decide (0<q)] :=
  Represents.less represents_zero hf

theorem not_lt_bit (p q : Rat) : (!decide (p<q))=decide (q≤p) := by
  by_cases h : p<q
  · have hn : ¬q≤p := Rat.not_le.mpr h
    simp [h,hn]
  · have hn : q≤p := Rat.not_lt.mp h
    simp [h,hn]

theorem ne_zero_bit (q : Rat) : (decide (q<0) || decide (0<q))=decide (q≠0) := by
  by_cases h : q=0
  · subst h
    simp [Rat.lt_irrefl]
  · rcases Rat.le_total (a:=q) (b:=0) with h1 | h1
    · have hl : q<0 := Rat.lt_of_le_of_ne h1 h
      simp [hl,h]
    · have hl : 0<q := Rat.lt_of_le_of_ne h1 (Ne.symm h)
      simp [hl,h]

theorem nonneg_spec {f : Complexity.Word → Complexity.Word} {w : Complexity.Word} {q : Rat}
    (hf : Represents (f w) q) : nonneg f w=[decide (0≤q)] := by
  rw [nonneg,combine_spec,lessZero_spec hf]
  exact congrArg (fun b => [b]) (not_lt_bit q 0)
theorem nonpos_spec {f : Complexity.Word → Complexity.Word} {w : Complexity.Word} {q : Rat}
    (hf : Represents (f w) q) : nonpos f w=[decide (q≤0)] := by
  rw [nonpos,combine_spec,zeroLess_spec hf]
  exact congrArg (fun b => [b]) (not_lt_bit 0 q)
theorem nonzero_spec {f : Complexity.Word → Complexity.Word} {w : Complexity.Word} {q : Rat}
    (hf : Represents (f w) q) : nonzero f w=[decide (q≠0)] := by
  rw [nonzero,combine_spec,lessZero_spec hf,zeroLess_spec hf]
  exact congrArg (fun b => [b]) (ne_zero_bit q)

/-! ### Points and vector operations -/

def RepresentsPoint (v : Complexity.Word) (p : Q3) : Prop :=
  Represents (firstWord v) p.x ∧ Represents (firstWord (secondWord v)) p.y ∧
    Represents (secondWord (secondWord v)) p.z

/-- Elementwise representation of a vertex list. -/
inductive PointList : List Complexity.Word → List Q3 → Prop where
  | nil : PointList [] []
  | cons {w : Complexity.Word} {ws : List Complexity.Word} {p : Q3} {vs : List Q3} :
      RepresentsPoint w p → PointList ws vs → PointList (w::ws) (p::vs)

def px (f : Complexity.Word → Complexity.Word) (w : Complexity.Word) := firstWord (f w)
def py (f : Complexity.Word → Complexity.Word) (w : Complexity.Word) := firstWord (secondWord (f w))
def pz (f : Complexity.Word → Complexity.Word) (w : Complexity.Word) := secondWord (secondWord (f w))

theorem px_polyTime (f : Complexity.Word → Complexity.Word) (hf : PolyTime f) : PolyTime (px f) :=
  polyTime_comp (g:=firstWord) firstWord_polyTime hf
theorem py_polyTime (f : Complexity.Word → Complexity.Word) (hf : PolyTime f) : PolyTime (py f) :=
  polyTime_comp (g:=fun v => firstWord (secondWord v)) (firstWord_polyTime.comp secondWord_polyTime) hf
theorem pz_polyTime (f : Complexity.Word → Complexity.Word) (hf : PolyTime f) : PolyTime (pz f) :=
  polyTime_comp (g:=fun v => secondWord (secondWord v)) (secondWord_polyTime.comp secondWord_polyTime) hf

def mk3 (fx fy fz : Complexity.Word → Complexity.Word) (w : Complexity.Word) :=
  pairWith fx (pairWith fy fz) w

theorem mk3_polyTime (fx fy fz : Complexity.Word → Complexity.Word) (hx : PolyTime fx)
    (hy : PolyTime fy) (hz : PolyTime fz) : PolyTime (mk3 fx fy fz) :=
  pairWith_polyTime _ _ hx (pairWith_polyTime _ _ hy hz)

theorem mk3_represents {fx fy fz : Complexity.Word → Complexity.Word} {w : Complexity.Word}
    {p : Q3} (hx : Represents (fx w) p.x) (hy : Represents (fy w) p.y)
    (hz : Represents (fz w) p.z) : RepresentsPoint (mk3 fx fy fz w) p := by
  simp only [RepresentsPoint,mk3,pairWith,firstWord_pair,secondWord_pair]
  exact ⟨hx,hy,hz⟩

def vsub (f g : Complexity.Word → Complexity.Word) :=
  mk3 (qsub (px f) (px g)) (qsub (py f) (py g)) (qsub (pz f) (pz g))
def vcross (f g : Complexity.Word → Complexity.Word) :=
  mk3 (qsub (qmul (py f) (pz g)) (qmul (pz f) (py g)))
    (qsub (qmul (pz f) (px g)) (qmul (px f) (pz g)))
    (qsub (qmul (px f) (py g)) (qmul (py f) (px g)))
def vdot (f g : Complexity.Word → Complexity.Word) :=
  qadd (qadd (qmul (px f) (px g)) (qmul (py f) (py g))) (qmul (pz f) (pz g))

theorem vsub_polyTime (f g : Complexity.Word → Complexity.Word) (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime (vsub f g) :=
  mk3_polyTime _ _ _ (qsub_polyTime _ _ (px_polyTime f hf) (px_polyTime g hg))
    (qsub_polyTime _ _ (py_polyTime f hf) (py_polyTime g hg))
    (qsub_polyTime _ _ (pz_polyTime f hf) (pz_polyTime g hg))

theorem vcross_polyTime (f g : Complexity.Word → Complexity.Word) (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime (vcross f g) :=
  mk3_polyTime _ _ _
    (qsub_polyTime _ _ (qmul_polyTime _ _ (py_polyTime f hf) (pz_polyTime g hg))
      (qmul_polyTime _ _ (pz_polyTime f hf) (py_polyTime g hg)))
    (qsub_polyTime _ _ (qmul_polyTime _ _ (pz_polyTime f hf) (px_polyTime g hg))
      (qmul_polyTime _ _ (px_polyTime f hf) (pz_polyTime g hg)))
    (qsub_polyTime _ _ (qmul_polyTime _ _ (px_polyTime f hf) (py_polyTime g hg))
      (qmul_polyTime _ _ (py_polyTime f hf) (px_polyTime g hg)))

theorem vdot_polyTime (f g : Complexity.Word → Complexity.Word) (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime (vdot f g) :=
  qadd_polyTime _ _
    (qadd_polyTime _ _ (qmul_polyTime _ _ (px_polyTime f hf) (px_polyTime g hg))
      (qmul_polyTime _ _ (py_polyTime f hf) (py_polyTime g hg)))
    (qmul_polyTime _ _ (pz_polyTime f hf) (pz_polyTime g hg))

theorem vsub_represents {f g : Complexity.Word → Complexity.Word} {w : Complexity.Word}
    {u v : Q3} (hf : RepresentsPoint (f w) u) (hg : RepresentsPoint (g w) v) :
    RepresentsPoint (vsub f g w) (sub3 u v) :=
  mk3_represents (p:=sub3 u v) (qsub_represents hf.1 hg.1) (qsub_represents hf.2.1 hg.2.1)
    (qsub_represents hf.2.2 hg.2.2)

theorem vcross_represents {f g : Complexity.Word → Complexity.Word} {w : Complexity.Word}
    {u v : Q3} (hf : RepresentsPoint (f w) u) (hg : RepresentsPoint (g w) v) :
    RepresentsPoint (vcross f g w) (cross3 u v) :=
  mk3_represents (p:=cross3 u v)
    (qsub_represents (qmul_represents hf.2.1 hg.2.2) (qmul_represents hf.2.2 hg.2.1))
    (qsub_represents (qmul_represents hf.2.2 hg.1) (qmul_represents hf.1 hg.2.2))
    (qsub_represents (qmul_represents hf.1 hg.2.1) (qmul_represents hf.2.1 hg.1))

theorem vdot_represents {f g : Complexity.Word → Complexity.Word} {w : Complexity.Word}
    {u v : Q3} (hf : RepresentsPoint (f w) u) (hg : RepresentsPoint (g w) v) :
    Represents (vdot f g w) (dot3 u v) :=
  qadd_represents (qadd_represents (qmul_represents hf.1 hg.1) (qmul_represents hf.2.1 hg.2.1))
    (qmul_represents hf.2.2 hg.2.2)

/-! ### The supporting-triple test on `pairWords (a,(b,c)) vertices` -/

def ctxA (v : Complexity.Word) := firstWord (firstWord v)
def ctxB (v : Complexity.Word) := firstWord (secondWord (firstWord v))
def ctxC (v : Complexity.Word) := secondWord (secondWord (firstWord v))

theorem ctxA_polyTime : PolyTime ctxA := firstWord_polyTime.comp firstWord_polyTime
theorem ctxB_polyTime : PolyTime ctxB :=
  polyTime_comp (g:=fun v => firstWord (secondWord v)) (firstWord_polyTime.comp secondWord_polyTime)
    firstWord_polyTime
theorem ctxC_polyTime : PolyTime ctxC :=
  polyTime_comp (g:=fun v => secondWord (secondWord v)) (secondWord_polyTime.comp secondWord_polyTime)
    firstWord_polyTime

def normalW : Complexity.Word → Complexity.Word := vcross (vsub ctxB ctxA) (vsub ctxC ctxA)
def signW : Complexity.Word → Complexity.Word := vdot normalW (vsub secondWord ctxA)

theorem normalW_polyTime : PolyTime normalW :=
  vcross_polyTime _ _ (vsub_polyTime _ _ ctxB_polyTime ctxA_polyTime)
    (vsub_polyTime _ _ ctxC_polyTime ctxA_polyTime)
theorem signW_polyTime : PolyTime signW :=
  vdot_polyTime _ _ normalW_polyTime (vsub_polyTime _ _ secondWord_polyTime ctxA_polyTime)

def contextOnly : Complexity.Word → Complexity.Word := pairWith firstWord RegisteredBooleanWords.emptyWord
def nondegenerate (w : Complexity.Word) : Complexity.Word := nonzero (vdot normalW normalW) (contextOnly w)
def supportingWord : Complexity.Word → Complexity.Word :=
  combine (· && ·) nondegenerate
    (combine (· || ·) (allWith (nonneg signW)) (allWith (nonpos signW)))

theorem nondegenerate_polyTime : PolyTime nondegenerate :=
  polyTime_comp (g:=nonzero (vdot normalW normalW))
    (nonzero_polyTime _ (vdot_polyTime _ _ normalW_polyTime normalW_polyTime))
    (pairWith_polyTime _ _ firstWord_polyTime RegisteredBooleanWords.emptyWord_polyTime)

/-- All-input registered polynomial time of the complete supporting test. -/
theorem supportingWord_polyTime : PolyTime supportingWord :=
  combine_polyTime _ _ _ nondegenerate_polyTime
    (combine_polyTime _ _ _ (allWith_polyTime _ (nonneg_polyTime _ signW_polyTime))
      (allWith_polyTime _ (nonpos_polyTime _ signW_polyTime)))

theorem normalW_represents (wa wb wc x : Complexity.Word) (a b c : Q3)
    (ha : RepresentsPoint wa a) (hb : RepresentsPoint wb b) (hc : RepresentsPoint wc c) :
    RepresentsPoint (normalW (pairWords (pairWords wa (pairWords wb wc)) x))
      (cross3 (sub3 b a) (sub3 c a)) := by
  apply vcross_represents
  · apply vsub_represents <;> simpa [ctxA,ctxB]
  · apply vsub_represents <;> simpa [ctxA,ctxC]

theorem signW_represents (wa wb wc x : Complexity.Word) (a b c p : Q3)
    (ha : RepresentsPoint wa a) (hb : RepresentsPoint wb b) (hc : RepresentsPoint wc c)
    (hp : RepresentsPoint x p) :
    Represents (signW (pairWords (pairWords wa (pairWords wb wc)) x))
      (dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 p a)) := by
  apply vdot_represents (normalW_represents wa wb wc x a b c ha hb hc)
  apply vsub_represents <;> simpa [ctxA]

theorem all_nonneg (wa wb wc : Complexity.Word) (a b c : Q3)
    (ha : RepresentsPoint wa a) (hb : RepresentsPoint wb b) (hc : RepresentsPoint wc c)
    (ws : List Complexity.Word) (vs : List Q3) (hvs : PointList ws vs) :
    ws.all (fun x => (nonneg signW (pairWords (pairWords wa (pairWords wb wc)) x)).headD false)=
      vs.all (fun p => decide (0≤dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 p a))) := by
  induction hvs with
  | nil => rfl
  | cons hp _ ih =>
    rw [List.all_cons,List.all_cons,ih,nonneg_spec (signW_represents wa wb wc _ a b c _ ha hb hc hp)]
    rfl

theorem all_nonpos (wa wb wc : Complexity.Word) (a b c : Q3)
    (ha : RepresentsPoint wa a) (hb : RepresentsPoint wb b) (hc : RepresentsPoint wc c)
    (ws : List Complexity.Word) (vs : List Q3) (hvs : PointList ws vs) :
    ws.all (fun x => (nonpos signW (pairWords (pairWords wa (pairWords wb wc)) x)).headD false)=
      vs.all (fun p => decide (dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 p a)≤0)) := by
  induction hvs with
  | nil => rfl
  | cons hp _ ih =>
    rw [List.all_cons,List.all_cons,ih,nonpos_spec (signW_represents wa wb wc _ a b c _ ha hb hc hp)]
    rfl

/-- The registered output bit on represented points, in terms of the
original rational vector operations. -/
theorem supportingWord_spec (wa wb wc : Complexity.Word) (a b c : Q3)
    (ha : RepresentsPoint wa a) (hb : RepresentsPoint wb b) (hc : RepresentsPoint wc c)
    (ws : List Complexity.Word) (vs : List Q3) (hvs : PointList ws vs) :
    supportingWord (pairWords (pairWords wa (pairWords wb wc)) (encodeList ws))=
      [decide (sq3 (cross3 (sub3 b a) (sub3 c a))≠0) &&
        ((vs.map fun p => dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 p a)).all (fun s => decide (0≤s)) ||
         (vs.map fun p => dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 p a)).all (fun s => decide (s≤0)))] := by
  have hn := normalW_represents wa wb wc [] a b c ha hb hc
  have hsq : Represents (vdot normalW normalW (pairWords (pairWords wa (pairWords wb wc)) []))
      (sq3 (cross3 (sub3 b a) (sub3 c a))) := vdot_represents hn hn
  have hnd : nondegenerate (pairWords (pairWords wa (pairWords wb wc)) (encodeList ws))=
      [decide (sq3 (cross3 (sub3 b a) (sub3 c a))≠0)] := by
    have hctx : contextOnly (pairWords (pairWords wa (pairWords wb wc)) (encodeList ws))=
        pairWords (pairWords wa (pairWords wb wc)) [] := by
      simp [contextOnly,pairWith,RegisteredBooleanWords.emptyWord]
    rw [nondegenerate,hctx]
    exact nonzero_spec hsq
  rw [supportingWord,combine_spec,combine_spec,hnd,allWith_spec,allWith_spec,
    all_nonneg wa wb wc a b c ha hb hc ws vs hvs,all_nonpos wa wb wc a b c ha hb hc ws vs hvs,
    List.all_map,List.all_map]
  rfl

/-- Agreement with the unchanged target predicate for one labelled triple:
when the three context words represent the labelled vertices and the list
represents all vertices, the output is exactly `BinaryTarget.supporting`. -/
theorem supportingWord_target (vs : List Q3) (f : BinaryTarget.FacetLabel)
    (wa wb wc : Complexity.Word) (ws : List Complexity.Word)
    (ha : RepresentsPoint wa (BinaryTarget.pointAt vs f.a))
    (hb : RepresentsPoint wb (BinaryTarget.pointAt vs f.b))
    (hc : RepresentsPoint wc (BinaryTarget.pointAt vs f.c))
    (hvs : PointList ws vs) :
    supportingWord (pairWords (pairWords wa (pairWords wb wc)) (encodeList ws))=
      [BinaryTarget.supporting vs f] := by
  rw [supportingWord_spec wa wb wc _ _ _ ha hb hc ws vs hvs]
  rfl

end ConvexUnfolding.SectionF.SupportingPlaneProgram
