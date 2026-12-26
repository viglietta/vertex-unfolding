module

public import ConvexUnfolding.Nets.Strong.ClosedContact
public import ConvexUnfolding.Machines.Verifier.PairOverlap

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered exact closed-contact pair test

Module `ConvexUnfolding.Nets.Strong.ClosedPairW`.

This module gives a registered transducer `strongPairW` and proves

* `strongPairW_polyTime : PolyTime strongPairW` on every input word;
* `strongPairW_spec`: on `pairWords sW (pairWords tW [g 0, g 1, g 2])`, where
  `sW`, `tW` represent planar rational triangles `s`, `t` in the format
  `PairOverlap.RepTri`, the output is exactly `[ClosedContact.strongPair s t g]`.

Every branch of `strongPair` is executed: both `positiveOrder` reorderings and
the counterclockwise tests (reusing `PairOverlap.posW`, `triOrientW`), the
mask permutation of `orderMask`, and for each of the three corners the mixed
Fourier–Motzkin system `sysFor` (six oriented edges, one strict), its
first-coordinate elimination with zero branch, pair branch and strictness
`st_p || st_n`, and both families of mixed one-variable conditions of
`check1M`. As in `PairOverlap`, the filtered lists are replaced by a fixed
42-entry guarded list; `eliminateM_guarded` and `check1M_guarded` prove in pure
Lean that this gives exactly the inherited-style list and Boolean.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Strong.ClosedPairW

open Complexity
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.SignedRationalField
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionF.SupportingPlaneProgram
open ConvexUnfolding.SectionG.PairOverlap
open ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.SectionI.Strong.MixedFeasibility
open ConvexUnfolding.SectionI.Strong.ClosedContact

set_option linter.unusedSimpArgs false

/-! ### Pure Lean: guarded presentation of the mixed elimination -/

abbrev Atom := LinearFeasibility.Two Rat × Bool
abbrev Entry := Bool × (LinearFeasibility.One Rat × Bool)

def guardedM (qs : List Atom) : List Entry :=
  qs.map (fun q => (decide (q.1.a=0), ((⟨q.1.b, q.1.c⟩ : LinearFeasibility.One Rat), q.2))) ++
  qs.flatMap (fun p => qs.map (fun n =>
    (decide (0<p.1.a) && decide (n.1.a<0), (LinearFeasibility.combine p.1 n.1, p.2 || n.2))))

theorem flatMap_filter_guardM (l qs : List Atom) :
    (l.filter fun p => decide (0<p.1.a)).flatMap
        (fun p => (qs.filter fun n => decide (n.1.a<0)).map
          (fun n => (LinearFeasibility.combine p.1 n.1, p.2 || n.2))) =
      l.flatMap (fun p => (qs.filter fun n => decide (0<p.1.a) && decide (n.1.a<0)).map
        (fun n => (LinearFeasibility.combine p.1 n.1, p.2 || n.2))) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases h : 0<p.1.a
    · simp [h, ih]
    · simp [h, ih]

theorem eliminateM_guarded (qs : List Atom) :
    eliminateM qs=((guardedM qs).filter (·.1)).map (·.2) := by
  unfold eliminateM guardedM
  rw [List.filter_append, List.map_append, flatMap_filter_guardM qs qs,
    List.filter_flatMap, List.map_flatMap, filter_map_guard]
  congr 1
  congr 1
  funext p
  rw [filter_map_guard]

/-- `check1M` with the filter expressed by guards. -/
def check1MG (G : List Entry) : Bool :=
  G.all (fun x => !x.1 || (!decide (x.2.1.a=0) || holdsB x.2.2 x.2.1.c)) &&
  G.all (fun x => !x.1 || G.all (fun y => !y.1 ||
    (!decide (0<x.2.1.a) || !decide (y.2.1.a<0) ||
      holdsB (x.2.2 || y.2.2) (x.2.1.a*y.2.1.c-y.2.1.a*x.2.1.c))))

theorem check1M_guarded (G : List Entry) :
    check1M ((G.filter (·.1)).map (·.2))=check1MG G := by
  simp only [check1M, check1MG, List.all_map, List.all_filter, Function.comp_def]

theorem check2M_guarded (qs : List Atom) : check2M qs=check1MG (guardedM qs) := by
  rw [check2M, eliminateM_guarded, check1M_guarded]

/-! ### Representations -/

/-- An atom `pairWords twoW [st]`. -/
def RepAtom (w : Complexity.Word) (q : Atom) : Prop :=
  RepTwo (firstWord w) q.1 ∧ secondWord w=[q.2]

/-- An entry `pairWords [guard] (pairWords a (pairWords c [st]))`. -/
def RepEntry (w : Complexity.Word) (x : Entry) : Prop :=
  firstWord w=[x.1] ∧ Represents (firstWord (secondWord w)) x.2.1.a ∧
    Represents (firstWord (secondWord (secondWord w))) x.2.1.c ∧
    secondWord (secondWord (secondWord w))=[x.2.2]

/-! ### Mixed constraint words -/

def atomW (E : Prog) (st : Bool) : Prog := pairWith E (constWord [st])

theorem atomW_polyTime (E : Prog) (st : Bool) (hE : PolyTime E) : PolyTime (atomW E st) :=
  pairWith_polyTime _ _ hE (constWord_polyTime _)

theorem atomW_rep {E : Prog} {w : Complexity.Word} {q : LinearFeasibility.Two Rat} (st : Bool)
    (h : RepTwo (E w) q) : RepAtom (atomW E st w) (q, st) := by
  refine ⟨?_, ?_⟩
  · simpa only [atomW, pairWith, firstWord_pair] using h
  · simp only [atomW, pairWith, secondWord_pair, constWord]

def sysForW (S T : Prog) (k : Fin 3) : List Prog :=
  [atomW (edgeW (cA S) (cB S)) (decide (k.val=2)), atomW (edgeW (cB S) (cC S)) (decide (k.val=0)),
   atomW (edgeW (cC S) (cA S)) (decide (k.val=1)),
   atomW (edgeW (cA T) (cB T)) false, atomW (edgeW (cB T) (cC T)) false,
   atomW (edgeW (cC T) (cA T)) false]

theorem sysForW_polyTime (S T : Prog) (hS : PolyTime S) (hT : PolyTime T) (k : Fin 3) :
    ∀ f ∈ sysForW S T k, PolyTime f := by
  intro f hf
  simp only [sysForW, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact atomW_polyTime _ _ (edgeW_polyTime _ _ (by first
      | exact cA_polyTime _ hS | exact cB_polyTime _ hS | exact cC_polyTime _ hS
      | exact cA_polyTime _ hT | exact cB_polyTime _ hT | exact cC_polyTime _ hT)
      (by first
      | exact cA_polyTime _ hS | exact cB_polyTime _ hS | exact cC_polyTime _ hS
      | exact cA_polyTime _ hT | exact cB_polyTime _ hT | exact cC_polyTime _ hT))

theorem sysForW_rep {S T : Prog} {w : Complexity.Word} {s t : Triangle Rat}
    (hs : RepTri (S w) s) (ht : RepTri (T w) t) (k : Fin 3) :
    Rel2 (fun f q => RepAtom (f w) q) (sysForW S T k) (sysFor s t k) := by
  unfold sysForW sysFor
  exact Rel2.cons (atomW_rep _ (edgeW_rep hs.1 hs.2.1)) (Rel2.cons (atomW_rep _ (edgeW_rep hs.2.1 hs.2.2))
    (Rel2.cons (atomW_rep _ (edgeW_rep hs.2.2 hs.1)) (Rel2.cons (atomW_rep _ (edgeW_rep ht.1 ht.2.1))
    (Rel2.cons (atomW_rep _ (edgeW_rep ht.2.1 ht.2.2)) (Rel2.cons (atomW_rep _ (edgeW_rep ht.2.2 ht.1))
      Rel2.nil)))))

/-! ### Guarded entries -/

/-- Projection entry: guard `a=0`, constraint `⟨b,c⟩`, same strictness. -/
def projMW (A : Prog) : Prog :=
  pairWith (isZeroW (fstP (fstP A)))
    (pairWith (fstP (sndP (fstP A))) (pairWith (sndP (sndP (fstP A))) (sndP A)))

theorem projMW_polyTime (A : Prog) (hA : PolyTime A) : PolyTime (projMW A) :=
  pairWith_polyTime _ _ (isZeroW_polyTime _ (fstP_polyTime _ (fstP_polyTime A hA)))
    (pairWith_polyTime _ _ (fstP_polyTime _ (sndP_polyTime _ (fstP_polyTime A hA)))
      (pairWith_polyTime _ _ (sndP_polyTime _ (sndP_polyTime _ (fstP_polyTime A hA)))
        (sndP_polyTime A hA)))

theorem projMW_rep {A : Prog} {w : Complexity.Word} {q : Atom} (h : RepAtom (A w) q) :
    RepEntry (projMW A w) (decide (q.1.a=0), ((⟨q.1.b, q.1.c⟩ : LinearFeasibility.One Rat), q.2)) := by
  simp only [RepEntry, projMW, pairWith, firstWord_pair, secondWord_pair]
  exact ⟨isZeroW_spec h.1.1, h.1.2.1, h.1.2.2, h.2⟩

/-- Pair entry: guard `0<p.a ∧ n.a<0`, constraint `combine p n`, strictness `st_p || st_n`. -/
def combMW (P N : Prog) : Prog :=
  pairWith (combine (· && ·) (zeroLess (fstP (fstP P))) (lessZero (fstP (fstP N))))
    (pairWith (qsub (qmul (fstP (fstP P)) (fstP (sndP (fstP N)))) (qmul (fstP (fstP N)) (fstP (sndP (fstP P)))))
      (pairWith (qsub (qmul (fstP (fstP P)) (sndP (sndP (fstP N)))) (qmul (fstP (fstP N)) (sndP (sndP (fstP P)))))
        (combine (· || ·) (sndP P) (sndP N))))

theorem combMW_polyTime (P N : Prog) (hP : PolyTime P) (hN : PolyTime N) :
    PolyTime (combMW P N) := by
  have hP1 := fstP_polyTime P hP
  have hN1 := fstP_polyTime N hN
  exact pairWith_polyTime _ _
    (combine_polyTime _ _ _ (zeroLess_polyTime _ (fstP_polyTime _ hP1))
      (lessZero_polyTime _ (fstP_polyTime _ hN1)))
    (pairWith_polyTime _ _
      (qsub_polyTime _ _ (qmul_polyTime _ _ (fstP_polyTime _ hP1)
          (fstP_polyTime _ (sndP_polyTime _ hN1)))
        (qmul_polyTime _ _ (fstP_polyTime _ hN1) (fstP_polyTime _ (sndP_polyTime _ hP1))))
      (pairWith_polyTime _ _
        (qsub_polyTime _ _ (qmul_polyTime _ _ (fstP_polyTime _ hP1)
            (sndP_polyTime _ (sndP_polyTime _ hN1)))
          (qmul_polyTime _ _ (fstP_polyTime _ hN1) (sndP_polyTime _ (sndP_polyTime _ hP1))))
        (combine_polyTime _ _ _ (sndP_polyTime P hP) (sndP_polyTime N hN))))

theorem combMW_rep {P N : Prog} {w : Complexity.Word} {p n : Atom}
    (hp : RepAtom (P w) p) (hn : RepAtom (N w) n) :
    RepEntry (combMW P N w)
      (decide (0<p.1.a) && decide (n.1.a<0), (LinearFeasibility.combine p.1 n.1, p.2 || n.2)) := by
  simp only [RepEntry, combMW, pairWith, firstWord_pair, secondWord_pair]
  rw [combine_spec, zeroLess_spec (f:=fstP (fstP P)) (w:=w) hp.1.1,
    lessZero_spec (f:=fstP (fstP N)) (w:=w) hn.1.1, combine_spec]
  refine ⟨rfl, qsub_represents (qmul_represents hp.1.1 hn.1.2.1) (qmul_represents hn.1.1 hp.1.2.1),
    qsub_represents (qmul_represents hp.1.1 hn.1.2.2) (qmul_represents hn.1.1 hp.1.2.2), ?_⟩
  show [(secondWord (P w)).headD false || (secondWord (N w)).headD false]=[p.2 || n.2]
  rw [hp.2, hn.2]
  rfl

def guardedMW (qs : List Prog) : Prog :=
  listW (qs.map projMW ++ qs.flatMap (fun P => qs.map (combMW P)))

theorem guardedMW_polyTime (qs : List Prog) (h : ∀ f ∈ qs, PolyTime f) :
    PolyTime (guardedMW qs) := by
  apply listW_polyTime
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hg
    exact projMW_polyTime Q (h Q hQ)
  · obtain ⟨P, hP, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hg
    exact combMW_polyTime P N (h P hP) (h N hN)

theorem guardedMW_rep {qsW : List Prog} {w : Complexity.Word} {qs : List Atom}
    (h : Rel2 (fun f q => RepAtom (f w) q) qsW qs) :
    ∃ ws, guardedMW qsW w=encodeList ws ∧ Rel2 RepEntry ws (guardedM qs) := by
  refine ⟨_, listW_spec _ w, ?_⟩
  rw [List.map_append, List.map_map, List.map_flatMap]
  unfold guardedM
  apply Rel2.append
  · exact Rel2.map h _ _ (fun f q hq => projMW_rep hq)
  · apply Rel2.flatMap h
    intro P p hp
    rw [List.map_map]
    exact Rel2.map h _ _ (fun N n hn => combMW_rep hp hn)

/-! ### The registered mixed `check1` on a guarded list -/

def entryCM : Prog := fun e => firstWord (secondWord (secondWord e))
def entrySt : Prog := fun e => secondWord (secondWord (secondWord e))

theorem entryCM_polyTime : PolyTime entryCM :=
  firstWord_polyTime.comp (secondWord_polyTime.comp secondWord_polyTime)
theorem entrySt_polyTime : PolyTime entrySt :=
  secondWord_polyTime.comp (secondWord_polyTime.comp secondWord_polyTime)

/-- `holdsB st v` with the flag word `st` and the rational word `v`. -/
def holdsW (st v : Prog) : Prog :=
  combine (· && ·) (nonneg v) (combine (fun s p => !s || p) st (zeroLess v))

theorem holdsW_polyTime (st v : Prog) (hs : PolyTime st) (hv : PolyTime v) : PolyTime (holdsW st v) :=
  combine_polyTime _ _ _ (nonneg_polyTime _ hv) (combine_polyTime _ _ _ hs (zeroLess_polyTime _ hv))

theorem holdsW_spec {st v : Prog} {w : Complexity.Word} {S : Bool} {V : Rat}
    (hs : st w=[S]) (hv : Represents (v w) V) : (holdsW st v w).headD false=holdsB S V := by
  rw [holdsW, combine_spec, combine_spec, nonneg_spec hv, zeroLess_spec hv, hs]
  rfl

/-- `!g || (!decide (a=0) || holdsB st c)`. -/
def test1M : Prog :=
  combine (fun g r => !g || r) entryGuard
    (combine (fun z h => !z || h) (isZeroW entryA) (holdsW entrySt entryCM))

theorem test1M_polyTime : PolyTime test1M :=
  combine_polyTime _ _ _ firstWord_polyTime
    (combine_polyTime _ _ _ (isZeroW_polyTime _ entryA_polyTime)
      (holdsW_polyTime _ _ entrySt_polyTime entryCM_polyTime))

theorem test1M_spec {e : Complexity.Word} {x : Entry} (h : RepEntry e x) :
    (test1M e).headD false=(!x.1 || (!decide (x.2.1.a=0) || holdsB x.2.2 x.2.1.c)) := by
  have ha : Represents (entryA e) x.2.1.a := h.2.1
  have hc : Represents (entryCM e) x.2.1.c := h.2.2.1
  have hs : entrySt e=[x.2.2] := h.2.2.2
  rw [test1M, combine_spec, combine_spec, isZeroW_spec ha, holdsW_spec hs hc]
  simp only [entryGuard, h.1, List.headD_cons]

def pCM : Prog := fun v => entryCM (firstWord v)
def nCM : Prog := fun v => entryCM (secondWord v)
def stOr : Prog := combine (· || ·) (fun v => entrySt (firstWord v)) (fun v => entrySt (secondWord v))

theorem pCM_polyTime : PolyTime pCM := polyTime_comp (g:=entryCM) entryCM_polyTime firstWord_polyTime
theorem nCM_polyTime : PolyTime nCM := polyTime_comp (g:=entryCM) entryCM_polyTime secondWord_polyTime
theorem stOr_polyTime : PolyTime stOr :=
  combine_polyTime _ _ _ (polyTime_comp (g:=entrySt) entrySt_polyTime firstWord_polyTime)
    (polyTime_comp (g:=entrySt) entrySt_polyTime secondWord_polyTime)

/-- On `pairWords x y`: `!g_y || (!decide (0<x.a) || !decide (y.a<0) || holdsB (x.st || y.st) …)`. -/
def test2M : Prog :=
  combine (fun h r => !h || r) (fun v => firstWord (secondWord v))
    (combine (fun a r => !a || r) (zeroLess pA)
      (combine (fun b r => !b || r) (lessZero nA)
        (holdsW stOr (qsub (qmul pA nCM) (qmul nA pCM)))))

theorem test2M_polyTime : PolyTime test2M :=
  combine_polyTime _ _ _ (firstWord_polyTime.comp secondWord_polyTime)
    (combine_polyTime _ _ _ (zeroLess_polyTime _ pA_polyTime)
      (combine_polyTime _ _ _ (lessZero_polyTime _ nA_polyTime)
        (holdsW_polyTime _ _ stOr_polyTime
          (qsub_polyTime _ _ (qmul_polyTime _ _ pA_polyTime nCM_polyTime)
            (qmul_polyTime _ _ nA_polyTime pCM_polyTime)))))

theorem test2M_spec {e f : Complexity.Word} {x y : Entry} (hx : RepEntry e x) (hy : RepEntry f y) :
    (test2M (pairWords e f)).headD false=
      (!y.1 || (!decide (0<x.2.1.a) || !decide (y.2.1.a<0) ||
        holdsB (x.2.2 || y.2.2) (x.2.1.a*y.2.1.c-y.2.1.a*x.2.1.c))) := by
  have hpa : Represents (pA (pairWords e f)) x.2.1.a := by simpa [pA, entryA] using hx.2.1
  have hpc : Represents (pCM (pairWords e f)) x.2.1.c := by simpa [pCM, entryCM] using hx.2.2.1
  have hna : Represents (nA (pairWords e f)) y.2.1.a := by simpa [nA, entryA] using hy.2.1
  have hnc : Represents (nCM (pairWords e f)) y.2.1.c := by simpa [nCM, entryCM] using hy.2.2.1
  have hst : stOr (pairWords e f)=[x.2.2 || y.2.2] := by
    rw [stOr, combine_spec]
    simp only [firstWord_pair, secondWord_pair]
    have h1 : entrySt e=[x.2.2] := hx.2.2.2
    have h2 : entrySt f=[y.2.2] := hy.2.2.2
    rw [h1, h2]
    rfl
  rw [test2M, combine_spec, combine_spec, combine_spec,
    zeroLess_spec hpa, lessZero_spec hna,
    holdsW_spec hst (qsub_represents (qmul_represents hpa hnc) (qmul_represents hna hpc))]
  simp only [secondWord_pair, hy.1, List.headD_cons, Bool.or_assoc]

def innerMW : Prog := fun v => allWith test2M (pairWith secondWord firstWord v)

theorem innerMW_polyTime : PolyTime innerMW :=
  polyTime_comp (g:=allWith test2M) (allWith_polyTime test2M test2M_polyTime)
    (pairWith_polyTime _ _ secondWord_polyTime firstWord_polyTime)

def outerMW : Prog := combine (fun g r => !g || r) (fun v => firstWord (secondWord v)) innerMW

theorem outerMW_polyTime : PolyTime outerMW :=
  combine_polyTime _ _ _ (firstWord_polyTime.comp secondWord_polyTime) innerMW_polyTime

def check1MW : Prog :=
  combine (· && ·) (allWord test1M) (fun w => allWith outerMW (pairWords w w))

theorem check1MW_polyTime : PolyTime check1MW :=
  combine_polyTime _ _ _ (allWord_polyTime test1M test1M_polyTime)
    (polyTime_comp (g:=allWith outerMW) (allWith_polyTime outerMW outerMW_polyTime)
      duplicate_polyTime)

theorem check1MW_spec {ws : List Complexity.Word} {G : List Entry}
    (h : Rel2 RepEntry ws G) : check1MW (encodeList ws)=[check1MG G] := by
  rw [check1MW, combine_spec, allWord_spec, allWith_spec]
  simp only [List.headD_cons, check1MG]
  congr 2
  · exact h.all_eq _ _ (fun e x hx => test1M_spec hx)
  · apply h.all_eq
    intro e x hx
    simp only [outerMW, combine_spec, innerMW, pairWith, firstWord_pair, secondWord_pair,
      allWith_spec, List.headD_cons, hx.1]
    congr 1
    exact h.all_eq _ _ (fun f y hy => (test2M_spec hx hy).trans (by simp only [Bool.or_assoc]))

/-! ### Feasibility of one mixed system -/

def feasW (atoms : List Prog) : Prog := fun w => check1MW (guardedMW atoms w)

theorem feasW_polyTime (atoms : List Prog) (h : ∀ f ∈ atoms, PolyTime f) : PolyTime (feasW atoms) :=
  polyTime_comp (g:=check1MW) check1MW_polyTime (guardedMW_polyTime _ h)

theorem feasW_spec {atoms : List Prog} {w : Complexity.Word} {qs : List Atom}
    (h : Rel2 (fun f q => RepAtom (f w) q) atoms qs) : feasW atoms w=[check2M qs] := by
  obtain ⟨ws, he, hr⟩ := guardedMW_rep h
  rw [feasW, he, check1MW_spec hr, check2M_guarded]

/-! ### The counterclockwise contact test and the full pair test -/

def notW (f : Prog) : Prog := combine (fun a _ => !a) f f

theorem notW_polyTime (f : Prog) (hf : PolyTime f) : PolyTime (notW f) :=
  combine_polyTime _ _ _ hf hf

def cornerTestW (S T : Prog) (gk : Prog) (k : Fin 3) : Prog :=
  combine (· || ·) gk (notW (feasW (sysForW S T k)))

theorem cornerTestW_polyTime (S T gk : Prog) (k : Fin 3) (hS : PolyTime S) (hT : PolyTime T)
    (hg : PolyTime gk) : PolyTime (cornerTestW S T gk k) :=
  combine_polyTime _ _ _ hg (notW_polyTime _ (feasW_polyTime _ (sysForW_polyTime S T hS hT k)))

theorem cornerTestW_spec {S T gk : Prog} {w : Complexity.Word} {s t : Triangle Rat} {b : Bool}
    (hs : RepTri (S w) s) (ht : RepTri (T w) t) (hg : (gk w).headD false=b) (k : Fin 3) :
    (cornerTestW S T gk k w).headD false=(b || !check2M (sysFor s t k)) := by
  rw [cornerTestW, combine_spec, notW, combine_spec, feasW_spec (sysForW_rep hs ht k), hg]
  rfl

def ccwContactW (S T g0 g1 g2 : Prog) : Prog :=
  combine (· && ·) (combine (· && ·) (cornerTestW S T g0 0) (cornerTestW S T g1 1))
    (cornerTestW S T g2 2)

theorem ccwContactW_polyTime (S T g0 g1 g2 : Prog) (hS : PolyTime S) (hT : PolyTime T)
    (h0 : PolyTime g0) (h1 : PolyTime g1) (h2 : PolyTime g2) : PolyTime (ccwContactW S T g0 g1 g2) :=
  combine_polyTime _ _ _ (combine_polyTime _ _ _ (cornerTestW_polyTime _ _ _ _ hS hT h0)
    (cornerTestW_polyTime _ _ _ _ hS hT h1)) (cornerTestW_polyTime _ _ _ _ hS hT h2)

theorem ccwContactW_spec {S T g0 g1 g2 : Prog} {w : Complexity.Word} {s t : Triangle Rat}
    {g : Fin 3 → Bool} (hs : RepTri (S w) s) (ht : RepTri (T w) t)
    (h0 : (g0 w).headD false=g 0) (h1 : (g1 w).headD false=g 1) (h2 : (g2 w).headD false=g 2) :
    ccwContactW S T g0 g1 g2 w=[ccwContact s t g] := by
  rw [ccwContactW, combine_spec, combine_spec, List.headD_cons,
    cornerTestW_spec hs ht h0, cornerTestW_spec hs ht h1, cornerTestW_spec hs ht h2]
  rfl

/-- Input projections on `pairWords sW (pairWords tW gW)`. -/
def inS : Prog := firstWord
def inT : Prog := fun w => firstWord (secondWord w)
def inG : Prog := fun w => secondWord (secondWord w)

theorem inT_polyTime : PolyTime inT := firstWord_polyTime.comp secondWord_polyTime
theorem inG_polyTime : PolyTime inG := secondWord_polyTime.comp secondWord_polyTime

/-- Bit `k` of the mask word. -/
def bitW : Nat → Prog
  | 0 => fun w => RegisteredWordViews.headWord (inG w)
  | k+1 => fun w => bitW k (pairWords (firstWord w)
      (pairWords (firstWord (secondWord w)) (RegisteredWordViews.tailWord (inG w))))

theorem bitW_polyTime : ∀ k, PolyTime (bitW k)
  | 0 => polyTime_comp (g:=RegisteredWordViews.headWord) RegisteredWordViews.headWord_polyTime
      inG_polyTime
  | k+1 => polyTime_comp (g:=bitW k) (bitW_polyTime k)
      (pairWith_polyTime _ _ firstWord_polyTime
        (pairWith_polyTime _ _ inT_polyTime
          (polyTime_comp (g:=RegisteredWordViews.tailWord) RegisteredWordViews.tailWord_polyTime
            inG_polyTime)))

theorem bitW_spec : ∀ (k : Nat) (a b G : Complexity.Word),
    (bitW k (pairWords a (pairWords b G))).headD false=G.getD k false
  | 0, a, b, G => by
      simp only [bitW, inG, secondWord_pair, RegisteredWordViews.headWord_spec, List.headD_cons]
      cases G <;> rfl
  | k+1, a, b, G => by
      simp only [bitW, inG, firstWord_pair, secondWord_pair]
      rw [bitW_spec k]
      cases G <;> simp [RegisteredWordViews.tailWord]

/-- Mask bit `k` in the corner order of `positiveOrder s`. -/
def obitW (k : Fin 3) : Prog :=
  condWord (zeroLess (triOrientW inS)) (bitW k.val) (bitW (swapIdx k).val)

theorem obitW_polyTime (k : Fin 3) : PolyTime (obitW k) :=
  condWord_polyTime _ _ _ (zeroLess_polyTime _ (triOrientW_polyTime _ firstWord_polyTime))
    (bitW_polyTime _) (bitW_polyTime _)

def maskWord (g : Fin 3 → Bool) : Complexity.Word := [g 0, g 1, g 2]

theorem maskWord_getD (g : Fin 3 → Bool) (k : Fin 3) : (maskWord g).getD k.val false=g k := by
  rcases fin3_cases k with rfl | rfl | rfl <;> rfl

theorem obitW_spec (sW tW : Complexity.Word) (s : Triangle Rat) (g : Fin 3 → Bool)
    (hs : RepTri sW s) (k : Fin 3) :
    (obitW k (pairWords sW (pairWords tW (maskWord g)))).headD false=orderMask s g k := by
  have hs' : RepTri (inS (pairWords sW (pairWords tW (maskWord g)))) s := by simpa [inS] using hs
  rw [obitW, condWord_spec, zeroLess_spec (triOrientW_rep hs'), orderMask]
  by_cases ho : 0<orient s.a s.b s.c
  · simp only [ho, decide_true, List.headD_cons, ite_true]
    rw [bitW_spec, maskWord_getD]
  · simp only [ho, decide_false, List.headD_cons, ite_false, Bool.false_eq_true]
    rw [bitW_spec, maskWord_getD]

theorem ccw_bits (s t : Triangle Rat) :
    (decide (0<orient s.a s.b s.c) && decide (0<orient t.a t.b t.c))=
      decide (Counterclockwise s ∧ Counterclockwise t) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rfl

/-- The registered exact closed-contact pair test on
`pairWords sW (pairWords tW [g 0, g 1, g 2])`. -/
def strongPairW : Prog :=
  combine (· && ·)
    (combine (· && ·) (zeroLess (triOrientW (posW inS))) (zeroLess (triOrientW (posW inT))))
    (ccwContactW (posW inS) (posW inT) (obitW 0) (obitW 1) (obitW 2))

theorem strongPairW_polyTime : PolyTime strongPairW :=
  combine_polyTime _ _ _
    (combine_polyTime _ _ _
      (zeroLess_polyTime _ (triOrientW_polyTime _ (posW_polyTime _ firstWord_polyTime)))
      (zeroLess_polyTime _ (triOrientW_polyTime _ (posW_polyTime _ inT_polyTime))))
    (ccwContactW_polyTime _ _ _ _ _ (posW_polyTime _ firstWord_polyTime)
      (posW_polyTime _ inT_polyTime) (obitW_polyTime 0) (obitW_polyTime 1) (obitW_polyTime 2))

/-- Exact agreement with `ClosedContact.strongPair` on represented triangles. -/
theorem strongPairW_spec (sW tW : Complexity.Word) (s t : Triangle Rat) (g : Fin 3 → Bool)
    (hs : RepTri sW s) (ht : RepTri tW t) :
    strongPairW (pairWords sW (pairWords tW (maskWord g)))=[strongPair s t g] := by
  have hs' : RepTri (inS (pairWords sW (pairWords tW (maskWord g)))) s := by simpa [inS] using hs
  have ht' : RepTri (inT (pairWords sW (pairWords tW (maskWord g)))) t := by simpa [inT] using ht
  have hps := posW_rep (T:=inS) hs'
  have hpt := posW_rep (T:=inT) ht'
  rw [strongPairW, combine_spec, combine_spec, zeroLess_spec (triOrientW_rep hps),
    zeroLess_spec (triOrientW_rep hpt),
    ccwContactW_spec (g:=orderMask s g) hps hpt (obitW_spec sW tW s g hs 0)
      (obitW_spec sW tW s g hs 1) (obitW_spec sW tW s g hs 2)]
  simp only [List.headD_cons, strongPair]
  rw [ccw_bits]


end ConvexUnfolding.SectionI.Strong.ClosedPairW
