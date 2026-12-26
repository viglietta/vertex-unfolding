module

public import ConvexUnfolding.Machines.SupportingPlaneProgram
public import ConvexUnfolding.Development.DeterministicTreeChecker

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered overlap classifier for one pair of placed planar triangles

This module gives a registered transducer `checkPairW` and proves

* `checkPairW_polyTime : PolyTime checkPairW` on every input word, and
* `checkPairW_spec`: on `pairWords sW tW`, where `sW` and `tW` represent planar
  rational triangles `s` and `t` (each corner `pairWords x y` of internal rationals with positive denominators), the output is exactly
  `[RationalDevelopmentCertificate.checkPair s t]` for the unchanged inherited
  definition at `K = Rat`.

Every branch of the original classifier is executed: the orientation test of
`positiveOrder` and the corner swap, both counterclockwise tests of
`validDisjoint`, the six strict edge constraints, the first-coordinate
Fourier-Motzkin elimination with its zero (projection) branch and its
positive/negative pair branch, and both families of one-variable
compatibility conditions of `check1`. The variable-length filtered lists of
`eliminate` are replaced by a fixed 42-entry list carrying an exact guard bit
per entry; `eliminate_guarded` and `check1_guarded` prove in pure Lean that
filtering by the guards gives exactly the inherited list and Boolean.

-/

@[expose] public section
namespace ConvexUnfolding.SectionG.PairOverlap

open Complexity
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.SignedRationalField
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionF.SupportingPlaneProgram
open ConvexUnfolding.TriangleSemantics

/-! ### Pure Lean: guarded presentation of the inherited elimination -/

/-- Every projection and every elimination pair, each with its exact guard. -/
def guarded (qs : List (LinearFeasibility.Two Rat)) : List (Bool × LinearFeasibility.One Rat) :=
  qs.map (fun q => (decide (q.a=0), LinearFeasibility.project q)) ++
  qs.flatMap (fun p => qs.map (fun n =>
    (decide (0<p.a) && decide (n.a<0), LinearFeasibility.combine p n)))

theorem flatMap_filter_guard (l qs : List (LinearFeasibility.Two Rat)) :
    (l.filter fun p => decide (0<p.a)).flatMap
        (fun p => (qs.filter fun n => decide (n.a<0)).map (LinearFeasibility.combine p)) =
      l.flatMap (fun p => (qs.filter fun n => decide (0<p.a) && decide (n.a<0)).map
        (LinearFeasibility.combine p)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases h : 0<p.a
    · simp [h, ih]
    · simp [h, ih]

/-- The inherited elimination list is the guarded list filtered by its guards. -/
theorem filter_map_guard {α β : Type} (l : List α) (g : α → Bool) (f : α → β) :
    ((l.map fun x => (g x, f x)).filter (·.1)).map (·.2)=(l.filter g).map f := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : g x=true <;> simp [h, ih]

/-- The inherited elimination list is the guarded list filtered by its guards. -/
theorem eliminate_guarded (qs : List (LinearFeasibility.Two Rat)) :
    LinearFeasibility.eliminate qs = ((guarded qs).filter (·.1)).map (·.2) := by
  unfold LinearFeasibility.eliminate guarded
  rw [List.filter_append, List.map_append, flatMap_filter_guard qs qs,
    List.filter_flatMap, List.map_flatMap, filter_map_guard]
  congr 1
  congr 1
  funext p
  rw [filter_map_guard]

/-- `check1` with the filter expressed by guards. -/
def check1G (G : List (Bool × LinearFeasibility.One Rat)) : Bool :=
  G.all (fun x => !x.1 || decide (x.2.a=0 → 0<x.2.c)) &&
  G.all (fun x => !x.1 || G.all (fun y =>
    !y.1 || decide (0<x.2.a → y.2.a<0 → 0<x.2.a*y.2.c-y.2.a*x.2.c)))

theorem check1_guarded (G : List (Bool × LinearFeasibility.One Rat)) :
    LinearFeasibility.check1 ((G.filter (·.1)).map (·.2)) = check1G G := by
  simp only [LinearFeasibility.check1, check1G, List.all_map, List.all_filter, Function.comp_def]

theorem check2_guarded (qs : List (LinearFeasibility.Two Rat)) :
    LinearFeasibility.check2 qs = check1G (guarded qs) := by
  rw [LinearFeasibility.check2, eliminate_guarded, check1_guarded]

/-! ### Elementwise relations -/

/-- A two-sided elementwise relation (core Lean has no `List.Forall₂`). -/
inductive Rel2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Rel2 R [] []
  | cons {x : α} {xs : List α} {y : β} {ys : List β} : R x y → Rel2 R xs ys → Rel2 R (x::xs) (y::ys)

theorem Rel2.all_eq {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Rel2 R xs ys) (p : α → Bool) (q : β → Bool) (hpq : ∀ x y, R x y → p x=q y) :
    xs.all p=ys.all q := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => rw [List.all_cons, List.all_cons, hpq _ _ hxy, ih]

theorem Rel2.map {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {xs : List α} {ys : List β} (h : Rel2 R xs ys) (f : α → γ) (g : β → δ)
    (hfg : ∀ x y, R x y → S (f x) (g y)) : Rel2 S (xs.map f) (ys.map g) := by
  induction h with
  | nil => exact Rel2.nil
  | cons hxy _ ih => exact Rel2.cons (hfg _ _ hxy) ih

theorem Rel2.append {α β : Type} {R : α → β → Prop} {xs xs' : List α} {ys ys' : List β}
    (h : Rel2 R xs ys) (h' : Rel2 R xs' ys') : Rel2 R (xs++xs') (ys++ys') := by
  induction h with
  | nil => exact h'
  | cons hxy _ ih => exact Rel2.cons hxy ih

theorem Rel2.flatMap {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {xs : List α} {ys : List β} (h : Rel2 R xs ys) (f : α → List γ) (g : β → List δ)
    (hfg : ∀ x y, R x y → Rel2 S (f x) (g y)) : Rel2 S (xs.flatMap f) (ys.flatMap g) := by
  induction h with
  | nil => exact Rel2.nil
  | cons hxy _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact Rel2.append (hfg _ _ hxy) ih

/-! ### Representations of planar data -/

abbrev Prog := Complexity.Word → Complexity.Word

/-- A planar point `pairWords x y` of internal rationals. -/
def RepPt (w : Complexity.Word) (p : Point Rat) : Prop :=
  Represents (firstWord w) p.1 ∧ Represents (secondWord w) p.2

/-- A planar triangle `pairWords a (pairWords b c)`. -/
def RepTri (w : Complexity.Word) (t : Triangle Rat) : Prop :=
  RepPt (firstWord w) t.a ∧ RepPt (firstWord (secondWord w)) t.b ∧
    RepPt (secondWord (secondWord w)) t.c

/-- A strict two-variable constraint `pairWords a (pairWords b c)`. -/
def RepTwo (w : Complexity.Word) (q : LinearFeasibility.Two Rat) : Prop :=
  Represents (firstWord w) q.a ∧ Represents (firstWord (secondWord w)) q.b ∧
    Represents (secondWord (secondWord w)) q.c

/-- A guarded one-variable constraint `pairWords [guard] (pairWords a c)`. -/
def RepOne (w : Complexity.Word) (x : Bool × LinearFeasibility.One Rat) : Prop :=
  firstWord w=[x.1] ∧ Represents (firstWord (secondWord w)) x.2.a ∧
    Represents (secondWord (secondWord w)) x.2.c

/-! ### Projections of programs -/

def fstP (f : Prog) : Prog := fun w => firstWord (f w)
def sndP (f : Prog) : Prog := fun w => secondWord (f w)

theorem fstP_polyTime (f : Prog) (hf : PolyTime f) : PolyTime (fstP f) :=
  polyTime_comp (g:=firstWord) firstWord_polyTime hf
theorem sndP_polyTime (f : Prog) (hf : PolyTime f) : PolyTime (sndP f) :=
  polyTime_comp (g:=secondWord) secondWord_polyTime hf

def cA (f : Prog) : Prog := fstP f
def cB (f : Prog) : Prog := fstP (sndP f)
def cC (f : Prog) : Prog := sndP (sndP f)

theorem cA_polyTime (f : Prog) (hf : PolyTime f) : PolyTime (cA f) := fstP_polyTime f hf
theorem cB_polyTime (f : Prog) (hf : PolyTime f) : PolyTime (cB f) :=
  fstP_polyTime _ (sndP_polyTime f hf)
theorem cC_polyTime (f : Prog) (hf : PolyTime f) : PolyTime (cC f) :=
  sndP_polyTime _ (sndP_polyTime f hf)

/-! ### Signed area and the counterclockwise reordering -/

/-- `orient a b p = (b.1-a.1)*(p.2-a.2) - (b.2-a.2)*(p.1-a.1)`. -/
def orientW (a b p : Prog) : Prog :=
  qsub (qmul (qsub (fstP b) (fstP a)) (qsub (sndP p) (sndP a)))
    (qmul (qsub (sndP b) (sndP a)) (qsub (fstP p) (fstP a)))

theorem orientW_polyTime (a b p : Prog) (ha : PolyTime a) (hb : PolyTime b) (hp : PolyTime p) :
    PolyTime (orientW a b p) :=
  qsub_polyTime _ _
    (qmul_polyTime _ _ (qsub_polyTime _ _ (fstP_polyTime b hb) (fstP_polyTime a ha))
      (qsub_polyTime _ _ (sndP_polyTime p hp) (sndP_polyTime a ha)))
    (qmul_polyTime _ _ (qsub_polyTime _ _ (sndP_polyTime b hb) (sndP_polyTime a ha))
      (qsub_polyTime _ _ (fstP_polyTime p hp) (fstP_polyTime a ha)))

theorem orientW_rep {a b p : Prog} {w : Complexity.Word} {A B P : Point Rat}
    (ha : RepPt (a w) A) (hb : RepPt (b w) B) (hp : RepPt (p w) P) :
    Represents (orientW a b p w) (orient A B P) :=
  qsub_represents (qmul_represents (qsub_represents hb.1 ha.1) (qsub_represents hp.2 ha.2))
    (qmul_represents (qsub_represents hb.2 ha.2) (qsub_represents hp.1 ha.1))

def triOrientW (T : Prog) : Prog := orientW (cA T) (cB T) (cC T)

theorem triOrientW_polyTime (T : Prog) (hT : PolyTime T) : PolyTime (triOrientW T) :=
  orientW_polyTime _ _ _ (cA_polyTime T hT) (cB_polyTime T hT) (cC_polyTime T hT)

theorem triOrientW_rep {T : Prog} {w : Complexity.Word} {t : Triangle Rat}
    (h : RepTri (T w) t) : Represents (triOrientW T w) (orient t.a t.b t.c) :=
  orientW_rep h.1 h.2.1 h.2.2

def swapW (T : Prog) : Prog := pairWith (cA T) (pairWith (cC T) (cB T))

theorem swapW_polyTime (T : Prog) (hT : PolyTime T) : PolyTime (swapW T) :=
  pairWith_polyTime _ _ (cA_polyTime T hT)
    (pairWith_polyTime _ _ (cC_polyTime T hT) (cB_polyTime T hT))

theorem swapW_rep {T : Prog} {w : Complexity.Word} {t : Triangle Rat}
    (h : RepTri (T w) t) : RepTri (swapW T w) (RationalDevelopmentCertificate.swap t) := by
  simp only [RepTri, swapW, pairWith, firstWord_pair, secondWord_pair, cA, cB, cC, fstP, sndP]
  exact ⟨h.1, h.2.2, h.2.1⟩

/-- The registered `positiveOrder`: keep the triangle or exchange `b` and `c`. -/
def posW (T : Prog) : Prog := condWord (zeroLess (triOrientW T)) T (swapW T)

theorem posW_polyTime (T : Prog) (hT : PolyTime T) : PolyTime (posW T) :=
  condWord_polyTime _ _ _ (zeroLess_polyTime _ (triOrientW_polyTime T hT)) hT (swapW_polyTime T hT)

theorem posW_rep {T : Prog} {w : Complexity.Word} {t : Triangle Rat}
    (h : RepTri (T w) t) :
    RepTri (posW T w) (RationalDevelopmentCertificate.positiveOrder t) := by
  rw [posW, condWord_spec, zeroLess_spec (triOrientW_rep h)]
  unfold RationalDevelopmentCertificate.positiveOrder
  by_cases ho : 0<orient t.a t.b t.c
  · simp only [ho, decide_true, List.headD_cons, ite_true]
    exact h
  · simp only [ho, decide_false, List.headD_cons, ite_false, Bool.false_eq_true]
    exact swapW_rep h

/-! ### The six edge constraints -/

/-- `edge u v = ⟨u.2-v.2, v.1-u.1, (v.2-u.2)*u.1-(v.1-u.1)*u.2⟩`. -/
def edgeW (u v : Prog) : Prog :=
  pairWith (qsub (sndP u) (sndP v))
    (pairWith (qsub (fstP v) (fstP u))
      (qsub (qmul (qsub (sndP v) (sndP u)) (fstP u)) (qmul (qsub (fstP v) (fstP u)) (sndP u))))

theorem edgeW_polyTime (u v : Prog) (hu : PolyTime u) (hv : PolyTime v) : PolyTime (edgeW u v) :=
  pairWith_polyTime _ _ (qsub_polyTime _ _ (sndP_polyTime u hu) (sndP_polyTime v hv))
    (pairWith_polyTime _ _ (qsub_polyTime _ _ (fstP_polyTime v hv) (fstP_polyTime u hu))
      (qsub_polyTime _ _
        (qmul_polyTime _ _ (qsub_polyTime _ _ (sndP_polyTime v hv) (sndP_polyTime u hu))
          (fstP_polyTime u hu))
        (qmul_polyTime _ _ (qsub_polyTime _ _ (fstP_polyTime v hv) (fstP_polyTime u hu))
          (sndP_polyTime u hu))))

theorem edgeW_rep {u v : Prog} {w : Complexity.Word} {U V : Point Rat}
    (hu : RepPt (u w) U) (hv : RepPt (v w) V) :
    RepTwo (edgeW u v w) (TriangleDecision.edge U V) := by
  simp only [RepTwo, edgeW, pairWith, firstWord_pair, secondWord_pair]
  exact ⟨qsub_represents hu.2 hv.2, qsub_represents hv.1 hu.1,
    qsub_represents (qmul_represents (qsub_represents hv.2 hu.2) hu.1)
      (qmul_represents (qsub_represents hv.1 hu.1) hu.2)⟩

def constraintsW (S T : Prog) : List Prog :=
  [edgeW (cA S) (cB S), edgeW (cB S) (cC S), edgeW (cC S) (cA S),
   edgeW (cA T) (cB T), edgeW (cB T) (cC T), edgeW (cC T) (cA T)]

theorem constraintsW_polyTime (S T : Prog) (hS : PolyTime S) (hT : PolyTime T) :
    ∀ f ∈ constraintsW S T, PolyTime f := by
  intro f hf
  simp only [constraintsW, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact edgeW_polyTime _ _ (by first
      | exact cA_polyTime _ hS | exact cB_polyTime _ hS | exact cC_polyTime _ hS
      | exact cA_polyTime _ hT | exact cB_polyTime _ hT | exact cC_polyTime _ hT)
      (by first
      | exact cA_polyTime _ hS | exact cB_polyTime _ hS | exact cC_polyTime _ hS
      | exact cA_polyTime _ hT | exact cB_polyTime _ hT | exact cC_polyTime _ hT)

theorem constraintsW_rep {S T : Prog} {w : Complexity.Word} {s t : Triangle Rat}
    (hs : RepTri (S w) s) (ht : RepTri (T w) t) :
    Rel2 (fun f q => RepTwo (f w) q) (constraintsW S T) (TriangleDecision.constraints s t) := by
  unfold constraintsW TriangleDecision.constraints
  exact Rel2.cons (edgeW_rep hs.1 hs.2.1) (Rel2.cons (edgeW_rep hs.2.1 hs.2.2)
    (Rel2.cons (edgeW_rep hs.2.2 hs.1) (Rel2.cons (edgeW_rep ht.1 ht.2.1)
    (Rel2.cons (edgeW_rep ht.2.1 ht.2.2) (Rel2.cons (edgeW_rep ht.2.2 ht.1) Rel2.nil)))))

/-! ### Guarded elimination entries -/

/-- One registered bit `[decide (q=0)]`. -/
def isZeroW (f : Prog) : Prog := combine (fun a _ => !a) (nonzero f) (nonzero f)

theorem isZeroW_polyTime (f : Prog) (hf : PolyTime f) : PolyTime (isZeroW f) :=
  combine_polyTime _ _ _ (nonzero_polyTime f hf) (nonzero_polyTime f hf)

theorem isZeroW_spec {f : Prog} {w : Complexity.Word} {q : Rat} (hf : Represents (f w) q) :
    isZeroW f w=[decide (q=0)] := by
  rw [isZeroW, combine_spec, nonzero_spec hf]
  by_cases h : q=0 <;> simp [h]

/-- Projection entry: guard `q.a=0`, constraint `⟨q.b,q.c⟩`. -/
def projW (Q : Prog) : Prog :=
  pairWith (isZeroW (fstP Q)) (pairWith (fstP (sndP Q)) (sndP (sndP Q)))

theorem projW_polyTime (Q : Prog) (hQ : PolyTime Q) : PolyTime (projW Q) :=
  pairWith_polyTime _ _ (isZeroW_polyTime _ (fstP_polyTime Q hQ))
    (pairWith_polyTime _ _ (fstP_polyTime _ (sndP_polyTime Q hQ))
      (sndP_polyTime _ (sndP_polyTime Q hQ)))

theorem projW_rep {Q : Prog} {w : Complexity.Word} {q : LinearFeasibility.Two Rat}
    (h : RepTwo (Q w) q) :
    RepOne (projW Q w) (decide (q.a=0), LinearFeasibility.project q) := by
  simp only [RepOne, projW, pairWith, firstWord_pair, secondWord_pair]
  exact ⟨isZeroW_spec h.1, h.2.1, h.2.2⟩

/-- Pair entry: guard `0<p.a ∧ n.a<0`, constraint `combine p n`. -/
def combW (P N : Prog) : Prog :=
  pairWith (combine (· && ·) (zeroLess (fstP P)) (lessZero (fstP N)))
    (pairWith (qsub (qmul (fstP P) (fstP (sndP N))) (qmul (fstP N) (fstP (sndP P))))
      (qsub (qmul (fstP P) (sndP (sndP N))) (qmul (fstP N) (sndP (sndP P)))))

theorem combW_polyTime (P N : Prog) (hP : PolyTime P) (hN : PolyTime N) :
    PolyTime (combW P N) :=
  pairWith_polyTime _ _
    (combine_polyTime _ _ _ (zeroLess_polyTime _ (fstP_polyTime P hP))
      (lessZero_polyTime _ (fstP_polyTime N hN)))
    (pairWith_polyTime _ _
      (qsub_polyTime _ _ (qmul_polyTime _ _ (fstP_polyTime P hP)
          (fstP_polyTime _ (sndP_polyTime N hN)))
        (qmul_polyTime _ _ (fstP_polyTime N hN) (fstP_polyTime _ (sndP_polyTime P hP))))
      (qsub_polyTime _ _ (qmul_polyTime _ _ (fstP_polyTime P hP)
          (sndP_polyTime _ (sndP_polyTime N hN)))
        (qmul_polyTime _ _ (fstP_polyTime N hN) (sndP_polyTime _ (sndP_polyTime P hP)))))

theorem combW_rep {P N : Prog} {w : Complexity.Word} {p n : LinearFeasibility.Two Rat}
    (hp : RepTwo (P w) p) (hn : RepTwo (N w) n) :
    RepOne (combW P N w)
      (decide (0<p.a) && decide (n.a<0), LinearFeasibility.combine p n) := by
  simp only [RepOne, combW, pairWith, firstWord_pair, secondWord_pair]
  rw [combine_spec, zeroLess_spec (f:=fstP P) (w:=w) hp.1, lessZero_spec (f:=fstP N) (w:=w) hn.1]
  exact ⟨rfl, qsub_represents (qmul_represents hp.1 hn.2.1) (qmul_represents hn.1 hp.2.1),
    qsub_represents (qmul_represents hp.1 hn.2.2) (qmul_represents hn.1 hp.2.2)⟩

/-! ### Fixed-length registered lists -/

/-- `encodeList` of the outputs of a fixed list of programs. -/
def listW : List Prog → Prog
  | [] => fun _ => []
  | f::fs => pairWith f (listW fs)

theorem listW_spec (fs : List Prog) (w : Complexity.Word) :
    listW fs w=encodeList (fs.map (fun f => f w)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [listW, pairWith, ih, List.map_cons, encodeList]

theorem listW_polyTime (fs : List Prog) (h : ∀ f ∈ fs, PolyTime f) : PolyTime (listW fs) := by
  induction fs with
  | nil => exact RegisteredBooleanWords.emptyWord_polyTime
  | cons f fs ih =>
    exact pairWith_polyTime _ _ (h f (List.mem_cons_self ..))
      (ih (fun g hg => h g (List.mem_cons_of_mem _ hg)))

def guardedW (qs : List Prog) : Prog :=
  listW (qs.map projW ++ qs.flatMap (fun P => qs.map (combW P)))

theorem guardedW_polyTime (qs : List Prog) (h : ∀ f ∈ qs, PolyTime f) :
    PolyTime (guardedW qs) := by
  apply listW_polyTime
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hg
    exact projW_polyTime Q (h Q hQ)
  · obtain ⟨P, hP, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hg
    exact combW_polyTime P N (h P hP) (h N hN)

theorem guardedW_rep {qsW : List Prog} {w : Complexity.Word} {qs : List (LinearFeasibility.Two Rat)}
    (h : Rel2 (fun f q => RepTwo (f w) q) qsW qs) :
    ∃ ws, guardedW qsW w=encodeList ws ∧ Rel2 RepOne ws (guarded qs) := by
  refine ⟨_, listW_spec _ w, ?_⟩
  rw [List.map_append, List.map_map, List.map_flatMap]
  unfold guarded
  apply Rel2.append
  · exact Rel2.map h _ _ (fun f q hq => projW_rep hq)
  · apply Rel2.flatMap h
    intro P p hp
    rw [List.map_map]
    exact Rel2.map h _ _ (fun N n hn => combW_rep hp hn)

/-! ### The registered `check1` on a guarded list -/

def entryGuard : Prog := firstWord
def entryA : Prog := fun e => firstWord (secondWord e)
def entryC : Prog := fun e => secondWord (secondWord e)

theorem entryA_polyTime : PolyTime entryA := firstWord_polyTime.comp secondWord_polyTime
theorem entryC_polyTime : PolyTime entryC := secondWord_polyTime.comp secondWord_polyTime

/-- `!g || decide (a=0 → 0<c)`. -/
def test1 : Prog :=
  combine (fun g r => !g || r) entryGuard
    (combine (fun z c => !z || c) (isZeroW entryA) (zeroLess entryC))

theorem test1_polyTime : PolyTime test1 :=
  combine_polyTime _ _ _ firstWord_polyTime
    (combine_polyTime _ _ _ (isZeroW_polyTime _ entryA_polyTime)
      (zeroLess_polyTime _ entryC_polyTime))

theorem decide_imp (p q : Prop) [Decidable p] [Decidable q] :
    decide (p → q)=(!decide p || decide q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem test1_spec {e : Complexity.Word} {x : Bool × LinearFeasibility.One Rat} (h : RepOne e x) :
    (test1 e).headD false=(!x.1 || decide (x.2.a=0 → 0<x.2.c)) := by
  have ha : Represents (entryA e) x.2.a := h.2.1
  have hc : Represents (entryC e) x.2.c := h.2.2
  rw [test1, combine_spec, combine_spec, isZeroW_spec ha, zeroLess_spec hc, decide_imp]
  simp only [entryGuard, h.1, List.headD_cons]

def pA : Prog := fun v => entryA (firstWord v)
def pC : Prog := fun v => entryC (firstWord v)
def nA : Prog := fun v => entryA (secondWord v)
def nC : Prog := fun v => entryC (secondWord v)

theorem pA_polyTime : PolyTime pA := polyTime_comp (g:=entryA) entryA_polyTime firstWord_polyTime
theorem pC_polyTime : PolyTime pC := polyTime_comp (g:=entryC) entryC_polyTime firstWord_polyTime
theorem nA_polyTime : PolyTime nA := polyTime_comp (g:=entryA) entryA_polyTime secondWord_polyTime
theorem nC_polyTime : PolyTime nC := polyTime_comp (g:=entryC) entryC_polyTime secondWord_polyTime

/-- On `pairWords x y`: `!h || decide (0<p.a → n.a<0 → 0<p.a*n.c-n.a*p.c)`, where
`h` is the guard of `y`. -/
def test2 : Prog :=
  combine (fun h r => !h || r) (fun v => firstWord (secondWord v))
    (combine (fun a r => !a || r) (zeroLess pA)
      (combine (fun b r => !b || r) (lessZero nA)
        (zeroLess (qsub (qmul pA nC) (qmul nA pC)))))

theorem test2_polyTime : PolyTime test2 :=
  combine_polyTime _ _ _ (firstWord_polyTime.comp secondWord_polyTime)
    (combine_polyTime _ _ _ (zeroLess_polyTime _ pA_polyTime)
      (combine_polyTime _ _ _ (lessZero_polyTime _ nA_polyTime)
        (zeroLess_polyTime _ (qsub_polyTime _ _ (qmul_polyTime _ _ pA_polyTime nC_polyTime)
          (qmul_polyTime _ _ nA_polyTime pC_polyTime)))))

theorem test2_spec {e f : Complexity.Word} {x y : Bool × LinearFeasibility.One Rat}
    (hx : RepOne e x) (hy : RepOne f y) :
    (test2 (pairWords e f)).headD false=
      (!y.1 || decide (0<x.2.a → y.2.a<0 → 0<x.2.a*y.2.c-y.2.a*x.2.c)) := by
  have hpa : Represents (pA (pairWords e f)) x.2.a := by simpa [pA, entryA] using hx.2.1
  have hpc : Represents (pC (pairWords e f)) x.2.c := by simpa [pC, entryC] using hx.2.2
  have hna : Represents (nA (pairWords e f)) y.2.a := by simpa [nA, entryA] using hy.2.1
  have hnc : Represents (nC (pairWords e f)) y.2.c := by simpa [nC, entryC] using hy.2.2
  rw [test2, combine_spec, combine_spec, combine_spec,
    zeroLess_spec hpa, lessZero_spec hna,
    zeroLess_spec (qsub_represents (qmul_represents hpa hnc) (qmul_represents hna hpc)),
    decide_imp, decide_imp]
  simp only [secondWord_pair, hy.1, List.headD_cons]

/-- Inner scan for one fixed entry against the whole list. -/
def innerW : Prog := fun v => allWith test2 (pairWith secondWord firstWord v)

theorem innerW_polyTime : PolyTime innerW :=
  polyTime_comp (g:=allWith test2) (allWith_polyTime test2 test2_polyTime)
    (pairWith_polyTime _ _ secondWord_polyTime firstWord_polyTime)

/-- Outer entry test: the entry's guard, then the inner scan. -/
def outerW : Prog := combine (fun g r => !g || r) (fun v => firstWord (secondWord v)) innerW

theorem outerW_polyTime : PolyTime outerW :=
  combine_polyTime _ _ _ (firstWord_polyTime.comp secondWord_polyTime) innerW_polyTime

/-- The registered `check1` on `encodeList` of guarded entries. -/
def check1W : Prog :=
  combine (· && ·) (allWord test1) (fun w => allWith outerW (pairWords w w))

theorem check1W_polyTime : PolyTime check1W :=
  combine_polyTime _ _ _ (allWord_polyTime test1 test1_polyTime)
    (polyTime_comp (g:=allWith outerW) (allWith_polyTime outerW outerW_polyTime)
      duplicate_polyTime)

theorem check1W_spec {ws : List Complexity.Word} {G : List (Bool × LinearFeasibility.One Rat)}
    (h : Rel2 RepOne ws G) : check1W (encodeList ws)=[check1G G] := by
  rw [check1W, combine_spec, allWord_spec, allWith_spec]
  simp only [List.headD_cons, check1G]
  congr 2
  · exact h.all_eq _ _ (fun e x hx => test1_spec hx)
  · apply h.all_eq
    intro e x hx
    simp only [outerW, combine_spec, innerW, pairWith, firstWord_pair, secondWord_pair,
      allWith_spec, List.headD_cons, hx.1]
    congr 1
    exact h.all_eq _ _ (fun f y hy => test2_spec hx hy)

/-! ### Intersection, disjointness and the complete pair test -/

def intersectsW (S T : Prog) : Prog := fun w => check1W (guardedW (constraintsW S T) w)

theorem intersectsW_polyTime (S T : Prog) (hS : PolyTime S) (hT : PolyTime T) :
    PolyTime (intersectsW S T) :=
  polyTime_comp (g:=check1W) check1W_polyTime
    (guardedW_polyTime _ (constraintsW_polyTime S T hS hT))

theorem intersectsW_spec {S T : Prog} {w : Complexity.Word} {s t : Triangle Rat}
    (hs : RepTri (S w) s) (ht : RepTri (T w) t) :
    intersectsW S T w=[TriangleDecision.intersects s t] := by
  obtain ⟨ws, he, hr⟩ := guardedW_rep (constraintsW_rep hs ht)
  rw [intersectsW, he, check1W_spec hr, TriangleDecision.intersects, check2_guarded]

/-- The registered `validDisjoint`. -/
def validDisjointW (S T : Prog) : Prog :=
  combine (fun a b => a && !b)
    (combine (· && ·) (zeroLess (triOrientW S)) (zeroLess (triOrientW T))) (intersectsW S T)

theorem validDisjointW_polyTime (S T : Prog) (hS : PolyTime S) (hT : PolyTime T) :
    PolyTime (validDisjointW S T) :=
  combine_polyTime _ _ _
    (combine_polyTime _ _ _ (zeroLess_polyTime _ (triOrientW_polyTime S hS))
      (zeroLess_polyTime _ (triOrientW_polyTime T hT)))
    (intersectsW_polyTime S T hS hT)

theorem validDisjointW_spec {S T : Prog} {w : Complexity.Word} {s t : Triangle Rat}
    (hs : RepTri (S w) s) (ht : RepTri (T w) t) :
    validDisjointW S T w=[TriangleDecision.validDisjoint s t] := by
  rw [validDisjointW, combine_spec, combine_spec, zeroLess_spec (triOrientW_rep hs),
    zeroLess_spec (triOrientW_rep ht), intersectsW_spec hs ht]
  simp only [List.headD_cons, TriangleDecision.validDisjoint, TriangleDecision.disjoint,
    Bool.decide_and]
  rfl

/-- The registered orientation-independent pair checker on `pairWords sW tW`. -/
def checkPairW : Prog := validDisjointW (posW firstWord) (posW secondWord)

theorem checkPairW_polyTime : PolyTime checkPairW :=
  validDisjointW_polyTime _ _ (posW_polyTime _ firstWord_polyTime)
    (posW_polyTime _ secondWord_polyTime)

/-- Exact agreement with the unchanged inherited pair classifier on
represented planar triangles. -/
theorem checkPairW_spec (sW tW : Complexity.Word) (s t : Triangle Rat)
    (hs : RepTri sW s) (ht : RepTri tW t) :
    checkPairW (pairWords sW tW)=[RationalDevelopmentCertificate.checkPair s t] := by
  have hs' : RepTri (firstWord (pairWords sW tW)) s := by simpa using hs
  have ht' : RepTri (secondWord (pairWords sW tW)) t := by simpa using ht
  rw [checkPairW, validDisjointW_spec (posW_rep (T:=firstWord) hs') (posW_rep (T:=secondWord) ht'),
    RationalDevelopmentCertificate.checkPair]

end ConvexUnfolding.SectionG.PairOverlap
