module

public import ConvexUnfolding.Nets.Fibers.DoubletClassification
public import ConvexUnfolding.Nets.Fibers.LabelGluing
public import ConvexUnfolding.Formula.CNSCounting

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The all-mask count identity, conditional on named geometric hypotheses

Formal counterpart of the design notes Sections 3 and 8 (addendum, Gap C) for the actual compiled CNS source (`BinarySource.parse`,
`BinarySource.compileSource`, unchanged `BinarySource.count`).

Proved here (all combinatorics unconditional, for every input):

* `acceptance_factorization`: an accepted mask is exactly an accepted exterior
  glued to `srcWord (recover sigma) beta`, `sigma` a padded subset solution;
* `allMaskBijection` (Theorem C, combinatorial core): explicit inverse maps
  `F` (`assemble`/`forwardMask`) and `I` (`extract`) on actual sorted labels,
  both composites the identity;
* `all_mask_count`: `#accepted masks = 2^r * G_raw * BinarySource.count bits`.

The hypotheses of these theorems are explicit named arguments, never structure
fields: `hFrame` (constructor incidences, Section 1.3/F6), `hLabels` (Lemma 3.4
label partition of the sorted `Body.edges`), `hCheck` (V and the definition of
`check_mask`), `hDecode` (the definition of `decode`, tests D1, D5-D7), `hUa`
(Proposition 4.6 from V, H1, H2(a), with Proposition U(a) from V, T'), `hH2a`
(H2'(a1)), `hH2b` (H2'(b)), `hUb` (Proposition U(b) from V, T', R1). None of
them is proved here. `chk`, `geo`, `extAcc` are abstract predicates: this module
does not connect `chk` to `BinaryTarget.count` of an actual output word (that
needs the registered constructor and V).
-/

@[expose] public section

namespace ConvexUnfolding.SectionG.AllMaskCount

open Complexity ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
  ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.SourcePatchCuts
  ConvexUnfolding.SectionG.DoubletClassification ConvexUnfolding.SectionG.LabelGluing
  ConvexUnfolding.CountingSimplePadding ConvexUnfolding.CountingBridge
  ConvexUnfolding.CountingSource ConvexUnfolding.MachineCounting

/-! ### Product counting -/

theorem sumWords_mul_left (n k : Nat) (f : Word → Nat) :
    sumWords n (fun w => k*f w)=k*sumWords n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [sumWords]; rw [ih,ih,Nat.mul_add]

theorem sumWords_mul_right (n k : Nat) (f : Word → Nat) :
    sumWords n (fun w => f w*k)=sumWords n f*k := by
  rw [Nat.mul_comm (sumWords n f)]
  have := sumWords_mul_left n k f
  rw [←this]; congr; funext w; exact Nat.mul_comm _ _

/-- Counting a product predicate on concatenated words. -/
theorem countWords_split (a b : Nat) (p q : Word → Bool) :
    countWords (a+b) (fun w => p (w.take a) && q (w.drop a))=countWords a p*countWords b q := by
  unfold countWords
  rw [sumWords_append]
  rw [←sumWords_mul_right]
  apply sumWords_congr
  intro u hu
  rw [←sumWords_mul_left]
  apply sumWords_congr
  intro v _
  have h1 : (u++v).take a=u := by rw [←hu]; simp
  have h2 : (u++v).drop a=v := by rw [←hu]; simp
  show (if p ((u++v).take a) && q ((u++v).drop a) then 1 else 0)=_
  rw [h1,h2]
  cases p u <;> cases q v <;> simp

theorem countWords_all (r : Nat) : countWords r (fun _ => true)=2^r := by
  unfold countWords
  induction r with
  | zero => rfl
  | succ r ih => simp only [sumWords] at ih ⊢; rw [ih,Nat.pow_succ]; omega

/-! ### Loads and selectors -/

theorem choose_split : ∀(ws : List Nat) (bs : List Bool), bs.length=ws.length →
    SATWeights.choose ws bs+SATWeights.choose ws (bs.map not)=ws.sum
  | [], [], _ => rfl
  | w::ws, b::bs, h => by
    simp only [SATWeights.choose,List.map_cons,List.sum_cons]
    have := choose_split ws bs (by simpa using h)
    cases b <;> simp <;> omega

/-- Owner word with no source owned by `X2`, as a selector (`true` = owned by `X0`). -/
def selector (o : List Nat) : List Bool := o.map (fun x => x==0)

theorem selector_owner_one (o : List Nat) (h : ∀x, x∈o → x<3 ∧ x≠2) :
    o.map (fun x => x==1)=(selector o).map not := by
  unfold selector; rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  have := h x hx
  have hx' : x=0 ∨ x=1 := by omega
  rcases hx' with rfl|rfl <;> rfl

theorem owners_selector (o : List Nat) (h : ∀x, x∈o → x<3 ∧ x≠2) :
    CountingPadding.owners (selector o)=o := by
  unfold selector CountingPadding.owners; rw [List.map_map]
  conv => rhs; rw [←List.map_id o]
  apply List.map_congr_left
  intro x hx
  have := h x hx
  have hx' : x=0 ∨ x=1 := by omega
  rcases hx' with rfl|rfl <;> rfl

theorem mem_of_getD {o : List Nat} {N : Nat} (hl : o.length=N)
    (h : ∀i, i<N → o.getD i 0<3 ∧ o.getD i 0≠2) : ∀x, x∈o → x<3 ∧ x≠2 := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  have := h i (by omega)
  simpa [List.getD_eq_getElem?_getD,hi] using this

/-! ### The compiled source -/

section Source
variable {bits : Word} {src : BinarySource.Source}

theorem compiled_facts (hp : BinarySource.parse bits=some src) :
    (BinarySource.compileSource src).weights.length=3*(BinarySource.compileSource src).triples ∧
    (BinarySource.compileSource src).weights.sum=3*(BinarySource.compileSource src).target := by
  have h := BinarySource.compiled_contract bits (BinarySource.compileSource src)
    (by simp [BinarySource.compile,hp])
  exact ⟨h.2.1,h.2.2.2.1⟩

/-- Lemma 3.3 (inherited): every padded solution is a lifted selector. -/
theorem padded_representation (hp : BinarySource.parse bits=some src) (σ : List Bool)
    (hl : σ.length=(BinarySource.compileSource src).weights.length)
    (hs : SATWeights.choose (BinarySource.compileSource src).weights σ=
      (BinarySource.compileSource src).target) :
    ∃ss, ss.length=(BinarySource.compileSource src).triples ∧ σ=liftBits ss := by
  obtain ⟨_,_,hsum,_,hbound⟩ := CountingCNF.balancedWeights_contract src.variables src.clauses
    (BinarySource.parse_covers bits src hp)
  obtain ⟨ss,hss,_,he⟩ := target_solution_representation _ _ _
    (defaultRadix_large _ _ hbound) hsum σ hl hs
  exact ⟨ss,hss,he⟩

end Source


/-! ### The all-mask theorem -/

/-- Combinatorial data of the scheduled body's labelled mesh (data only; every
property is a named hypothesis of the theorems below). `nE` labels in sorted
order, of which `nX` exterior labels and `9r` source-internal labels; `nQ`
source-free faces; `extEnds` the faces of each exterior label; the three ports
and their source-free faces; the position maps of the sorted label list. -/
structure Layout where
  nE : Nat
  nX : Nat
  nQ : Nat
  extEnds : Nat → Nat × Nat
  port : Nat → Nat
  portOuter : Nat → Nat
  extPos : Nat → Nat
  srcPos : Nat → Nat
  posLabel : Nat → Sum Nat Nat

section Main
variable (bits : Word) (src : BinarySource.Source) (L : Layout) (chk geo extAcc : Word → Bool)

/-- Exterior part of a full mask. -/
abbrev ext (m : Word) : Word := extPart L.nX L.extPos m
/-- Source part of a full mask (`9r` labels, order `3i+k`). -/
abbrev srcOf (m : Word) : Word := srcPart (3*(3*(BinarySource.compileSource src).triples)) L.srcPos m

/-- The forward map `F(sigma, beta, e)` on actual labels. -/
def forwardMask (σ β e : Word) : Word := glue L.nE L.posLabel e (srcWord (recover σ) β)

/-- The domain word `sigma ++ beta ++ e` (padded selector, routing bits, exterior). -/
def tripleCheck (w : Word) : Bool :=
  BinarySource.subsetCheck (BinarySource.compileSource src) (w.take (3*(BinarySource.compileSource src).triples)) &&
  ((fun _ => true) ((w.drop (3*(BinarySource.compileSource src).triples)).take (BinarySource.compileSource src).triples) &&
   extAcc ((w.drop (3*(BinarySource.compileSource src).triples)).drop (BinarySource.compileSource src).triples))

variable (hp : BinarySource.parse bits=some src)
  -- constructor incidences of the full dual graph
  (hFrame : FrameIncidence (3*(BinarySource.compileSource src).triples) L.nQ L.nX L.extEnds L.port L.portOuter)
  -- Lemma 3.4: the sorted label list is the disjoint union of exterior and source labels
  (hLabels : LabelPartition L.nE L.nX (3*(3*(BinarySource.compileSource src).triples)) L.extPos L.srcPos L.posLabel)
  -- V and the definition of `check_mask`: acceptance = dual spanning tree and no overlap
  (hCheck : ∀m, m.length=L.nE → (chk m=true ↔
    FullTree (3*(BinarySource.compileSource src).triples) L.nQ L.nX L.extEnds (ext L m) (srcOf src L m) ∧ geo m=true))
  -- definition of `decode`: accepted exteriors pass D1, D5-D7
  (hDecode : ∀e, extAcc e=true →
    DecodedForest (3*(BinarySource.compileSource src).triples) L.nQ L.nX L.extEnds L.port L.portOuter e)
  -- Proposition 4.6 (V, H1, H2(a)) with Proposition U(a) (V, T'): the exterior of an accepted mask is accepted
  (hUa : ∀m, m.length=L.nE → chk m=true → extAcc (ext L m)=true)
  -- H2'(a1): an accepted mask has loads at most (T, 2T) and no source owned by X2
  (hH2a : ∀m, m.length=L.nE → chk m=true → ∀o,
    IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src L m) o →
    SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun x => x==0))≤
      (BinarySource.compileSource src).target ∧
    SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun x => x==1))≤
      2*(BinarySource.compileSource src).target ∧
    ∀i, i<3*(BinarySource.compileSource src).triples → o.getD i 0≠2)
  -- H2'(b): for a lifted owner word no doublet has the cut pattern {UL, RU}
  (hH2b : ∀m, m.length=L.nE → chk m=true → ∀ss, ss.length=(BinarySource.compileSource src).triples →
    IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src L m) (CountingPadding.owners (liftBits ss)) →
    ∀t, t<(BinarySource.compileSource src).triples → ((srcOf src L m).drop (9*t)).take 9≠badBlock (ss.getD t false))
  -- Proposition U(b) (V, T', R1): F(sigma, beta, e) has no overlap for accepted e
  (hUb : ∀e σ β, extAcc e=true → σ.length=3*(BinarySource.compileSource src).triples →
    SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
    β.length=(BinarySource.compileSource src).triples → geo (forwardMask L σ β e)=true)

include hp hFrame hLabels hCheck hDecode hUa hH2a hH2b hUb

/-- **Acceptance factorization.** Under the named hypotheses, a mask is accepted
iff its exterior part is an accepted exterior state and its source part is
`srcWord (recover sigma) beta` for a padded subset solution `sigma` and routing
bits `beta`. -/
theorem acceptance_factorization (m : Word) (hm : m.length=L.nE) :
    chk m=true ↔ extAcc (ext L m)=true ∧ ∃σ β : Word,
      σ.length=3*(BinarySource.compileSource src).triples ∧
      SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target ∧
      β.length=(BinarySource.compileSource src).triples ∧ srcOf src L m=srcWord (recover σ) β := by
  obtain ⟨hwl,hsum⟩ := compiled_facts hp
  have hr5 := (BinarySource.compiled_contract bits (BinarySource.compileSource src)
    (by simp [BinarySource.compile,hp])).1
  have hN1 : 1≤3*(BinarySource.compileSource src).triples := by omega
  have hsl : (srcOf src L m).length=3*(3*(BinarySource.compileSource src).triples) := by simp [srcPart]
  constructor
  · intro hc
    have hx := hUa m hm hc
    obtain ⟨hft,_⟩ := (hCheck m hm).mp hc
    have hpt := (gluing hN1 hFrame (hDecode _ hx) hsl).mp hft
    have h3 := (source_patch_duality _ _ hsl).mp hpt
    obtain ⟨o,ho⟩ := ownerWord_exists h3
    obtain ⟨hl0,hl1,hno2⟩ := hH2a m hm hc o ho
    have hmem := mem_of_getD ho.1 (fun i hi => ⟨(ho.2 i hi).1,hno2 i hi⟩)
    have hσl : (selector o).length=3*(BinarySource.compileSource src).triples := by
      simp [selector,ho.1]
    have hsplit := choose_split (BinarySource.compileSource src).weights (selector o) (by rw [hσl,hwl])
    rw [←selector_owner_one o hmem,hsum] at hsplit
    have hT : SATWeights.choose (BinarySource.compileSource src).weights (selector o)=
        (BinarySource.compileSource src).target := by
      unfold selector at hsplit ⊢; omega
    obtain ⟨ss,hss,hσ⟩ := padded_representation hp (selector o) (by rw [hσl,hwl]) hT
    have hown : IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src L m)
        (CountingPadding.owners (liftBits ss)) := by
      rw [←hσ,owners_selector o hmem]; exact ho
    have hcls := lifted_cut_classification ss (srcOf src L m) (by rw [hsl,hss]; omega)
      (by rw [hss]; exact h3) (by rw [hss]; exact hown)
      (by rw [hss]; exact hH2b m hm hc ss hss hown)
    refine ⟨hx,selector o,betaOf (BinarySource.compileSource src).triples (srcOf src L m),hσl,hT,
      betaOf_length _ _,?_⟩
    rw [hσ,recover_liftBits]; rw [hss] at hcls; exact hcls
  · rintro ⟨hx,σ,β,hσl,hσT,hβ,hsrc⟩
    obtain ⟨ss,hss,hσ⟩ := padded_representation hp σ (by rw [hσl,hwl]) hσT
    have hrec : recover σ=ss := by rw [hσ,recover_liftBits]
    refine (hCheck m hm).mpr ⟨(gluing hN1 hFrame (hDecode _ hx) hsl).mpr ?_,?_⟩
    · rw [hsrc,hrec]
      have := srcWord_patchTree ss β (by rw [hβ,hss])
      rwa [hss] at this
    · have hm' : m=glue L.nE L.posLabel (ext L m) (srcOf src L m) := (glue_parts hLabels m hm).symm
      rw [hm',hsrc]
      exact hUb (ext L m) σ β hx hσl hσT hβ

/-- Accepted masks. -/
abbrev AccMask := {m : Word // m.length=L.nE ∧ chk m=true}
/-- The product domain: padded subset solution, routing bits, accepted exterior. -/
abbrev Domain := {w : Word // w.length=3*(BinarySource.compileSource src).triples+
  ((BinarySource.compileSource src).triples+L.nX) ∧ tripleCheck src extAcc w=true}

/-- The inverse extraction `I` of Section 8 on actual labels. -/
def extract (m : Word) : Word :=
  liftBits (sigmaOf (BinarySource.compileSource src).triples (srcOf src L m)) ++
  (betaOf (BinarySource.compileSource src).triples (srcOf src L m) ++ ext L m)

/-- The forward map `F` read on a domain word. -/
def assemble (w : Word) : Word :=
  forwardMask L (w.take (3*(BinarySource.compileSource src).triples))
    ((w.drop (3*(BinarySource.compileSource src).triples)).take (BinarySource.compileSource src).triples)
    ((w.drop (3*(BinarySource.compileSource src).triples)).drop (BinarySource.compileSource src).triples)

theorem extract_spec (m : Word) (hm : m.length=L.nE) (hc : chk m=true) :
    ∃σ β, σ.length=3*(BinarySource.compileSource src).triples ∧
      SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target ∧
      β.length=(BinarySource.compileSource src).triples ∧
      extract src L m=σ++(β++ext L m) ∧ srcOf src L m=srcWord (recover σ) β ∧
      liftBits (recover σ)=σ ∧ (recover σ).length=(BinarySource.compileSource src).triples := by
  obtain ⟨hwl,_⟩ := compiled_facts hp
  obtain ⟨_,σ,β,hσl,hσT,hβ,hsrc⟩ :=
    (acceptance_factorization bits src L chk geo extAcc hp hFrame hLabels hCheck hDecode hUa hH2a hH2b hUb
      m hm).mp hc
  obtain ⟨ss,hss,hσ⟩ := padded_representation hp σ (by rw [hσl,hwl]) hσT
  have hrec : recover σ=ss := by rw [hσ,recover_liftBits]
  refine ⟨σ,β,hσl,hσT,hβ,?_,hsrc,by rw [hrec,hσ],by rw [hrec,hss]⟩
  unfold extract
  rw [hsrc,hrec,← hss,sigmaOf_srcWord ss β (by rw [hβ,hss]),betaOf_srcWord ss β (by rw [hβ,hss]),
    ← hσ]

/-- **Theorem C, combinatorial core.** Under the named hypotheses, `F` and the
extraction `I` are inverse bijections between accepted masks and triples
(padded subset solution, routing bits in `{0,1}^r`, accepted exterior). -/
def allMaskBijection : SolutionBijection (AccMask L chk) (Domain src L extAcc) := by
  obtain ⟨hwl,_⟩ := compiled_facts hp
  refine ⟨fun m => ⟨extract src L m.val,?_⟩,fun w => ⟨assemble src L w.val,?_⟩,?_,?_⟩
  · obtain ⟨σ,β,hσl,hσT,hβ,he,_,_,_⟩ :=
      extract_spec bits src L chk geo extAcc hp hFrame hLabels hCheck hDecode hUa hH2a hH2b hUb
        m.val m.property.1 m.property.2
    have hxl : (ext L m.val).length=L.nX := by simp [extPart]
    rw [he]; refine ⟨by simp [hσl,hβ,hxl],?_⟩
    unfold tripleCheck
    have h1 : (σ++(β++ext L m.val)).take (3*(BinarySource.compileSource src).triples)=σ := by
      rw [← hσl]; simp
    have h2 : (σ++(β++ext L m.val)).drop (3*(BinarySource.compileSource src).triples)=β++ext L m.val := by
      rw [← hσl]; simp
    have h3 : (β++ext L m.val).drop (BinarySource.compileSource src).triples=ext L m.val := by
      rw [← hβ]; simp
    rw [h1,h2,h3,hUa m.val m.property.1 m.property.2]
    simp [BinarySource.subsetCheck,hσT]
  · obtain ⟨hwlen,hw⟩ := w.property
    unfold tripleCheck at hw
    simp only [Bool.and_eq_true,Bool.true_and,BinarySource.subsetCheck,decide_eq_true_eq] at hw
    obtain ⟨hσT,hx⟩ := hw
    refine ⟨by simp [assemble,forwardMask,glue],?_⟩
    have hel : ((w.val.drop (3*(BinarySource.compileSource src).triples)).drop
        (BinarySource.compileSource src).triples).length=L.nX := by simp; omega
    have hσl : (w.val.take (3*(BinarySource.compileSource src).triples)).length=
        3*(BinarySource.compileSource src).triples := by simp; omega
    have hβl : ((w.val.drop (3*(BinarySource.compileSource src).triples)).take
        (BinarySource.compileSource src).triples).length=(BinarySource.compileSource src).triples := by
      simp; omega
    obtain ⟨ss,hss,hσ⟩ := padded_representation hp _ (by rw [hσl,hwl]) hσT
    have hrec : recover (w.val.take (3*(BinarySource.compileSource src).triples))=ss := by
      rw [hσ,recover_liftBits]
    have hsl : (srcWord (recover (w.val.take (3*(BinarySource.compileSource src).triples)))
        ((w.val.drop (3*(BinarySource.compileSource src).triples)).take
          (BinarySource.compileSource src).triples)).length=3*(3*(BinarySource.compileSource src).triples) := by
      rw [hrec,srcWord_length ss _ (by rw [hβl,hss]),hss]; omega
    refine (acceptance_factorization bits src L chk geo extAcc hp hFrame hLabels hCheck hDecode hUa hH2a
      hH2b hUb _ (by simp [assemble,forwardMask,glue])).mpr ⟨?_,_,_,hσl,hσT,hβl,?_⟩
    · simp only [ext,assemble,forwardMask]; rw [extPart_glue hLabels _ _ hel]; exact hx
    · simp only [srcOf,assemble,forwardMask]; rw [srcPart_glue hLabels _ _ hsl]
  · intro m
    apply Subtype.ext
    obtain ⟨σ,β,hσl,_,hβ,he,hsrc,_,_⟩ :=
      extract_spec bits src L chk geo extAcc hp hFrame hLabels hCheck hDecode hUa hH2a hH2b hUb
        m.val m.property.1 m.property.2
    show assemble src L (extract src L m.val)=m.val
    rw [he]
    have h1 : (σ++(β++ext L m.val)).take (3*(BinarySource.compileSource src).triples)=σ := by
      rw [← hσl]; simp
    have h2 : (σ++(β++ext L m.val)).drop (3*(BinarySource.compileSource src).triples)=β++ext L m.val := by
      rw [← hσl]; simp
    have h3 : (β++ext L m.val).drop (BinarySource.compileSource src).triples=ext L m.val := by
      rw [← hβ]; simp
    have h4 : (β++ext L m.val).take (BinarySource.compileSource src).triples=β := by
      rw [← hβ]; simp
    unfold assemble forwardMask
    rw [h1,h2,h3,h4,← hsrc]
    exact glue_parts hLabels m.val m.property.1
  · intro w
    apply Subtype.ext
    obtain ⟨hwlen,hw⟩ := w.property
    unfold tripleCheck at hw
    simp only [Bool.and_eq_true,Bool.true_and,BinarySource.subsetCheck,decide_eq_true_eq] at hw
    obtain ⟨hσT,_⟩ := hw
    show extract src L (assemble src L w.val)=w.val
    have hel : ((w.val.drop (3*(BinarySource.compileSource src).triples)).drop
        (BinarySource.compileSource src).triples).length=L.nX := by simp; omega
    have hσl : (w.val.take (3*(BinarySource.compileSource src).triples)).length=
        3*(BinarySource.compileSource src).triples := by simp; omega
    have hβl : ((w.val.drop (3*(BinarySource.compileSource src).triples)).take
        (BinarySource.compileSource src).triples).length=(BinarySource.compileSource src).triples := by
      simp; omega
    obtain ⟨ss,hss,hσ⟩ := padded_representation hp _ (by rw [hσl,hwl]) hσT
    have hrec : recover (w.val.take (3*(BinarySource.compileSource src).triples))=ss := by
      rw [hσ,recover_liftBits]
    have hsl : (srcWord ss ((w.val.drop (3*(BinarySource.compileSource src).triples)).take
          (BinarySource.compileSource src).triples)).length=3*(3*(BinarySource.compileSource src).triples) := by
      rw [srcWord_length ss _ (by rw [hβl,hss]),hss]; omega
    unfold extract assemble forwardMask
    simp only [srcOf,ext]
    have e1 := sigmaOf_srcWord ss ((w.val.drop (3*(BinarySource.compileSource src).triples)).take
      (BinarySource.compileSource src).triples) (by rw [hβl,hss])
    have e2 := betaOf_srcWord ss ((w.val.drop (3*(BinarySource.compileSource src).triples)).take
      (BinarySource.compileSource src).triples) (by rw [hβl,hss])
    rw [hss] at e1 e2
    rw [hrec,srcPart_glue hLabels _ _ hsl,extPart_glue hLabels _ _ hel,e1,e2,← hσ,
      List.take_append_drop,List.take_append_drop]

/-- **The count identity** `Z = 2^r * G_raw * #SAT` for the actual compiled CNS
source, with the geometric facts as the named hypotheses above. Here
`countWords L.nE chk` is the number of accepted masks, `countWords L.nX extAcc`
is `G_raw`, and `BinarySource.count bits` is the unchanged source count. -/
theorem all_mask_count :
    countWords L.nE chk=2^(BinarySource.compileSource src).triples*countWords L.nX extAcc*
      BinarySource.count bits := by
  obtain ⟨hwl,_⟩ := compiled_facts hp
  have hb := countWords_bijection L.nE _ chk (tripleCheck src extAcc)
    (allMaskBijection bits src L chk geo extAcc hp hFrame hLabels hCheck hDecode hUa hH2a hH2b hUb)
  rw [hb]
  have hs1 := countWords_split (3*(BinarySource.compileSource src).triples)
    ((BinarySource.compileSource src).triples+L.nX)
    (BinarySource.subsetCheck (BinarySource.compileSource src))
    (fun w' => (fun _ => true) (w'.take (BinarySource.compileSource src).triples) &&
      extAcc (w'.drop (BinarySource.compileSource src).triples))
  have hs2 := countWords_split (BinarySource.compileSource src).triples L.nX (fun _ => true) extAcc
  unfold tripleCheck
  rw [hs1,hs2,countWords_all,BinarySource.count_eq_compiledCount]
  simp only [BinarySource.compiledCount,BinarySource.compile,hp,Option.map_some]
  rw [hwl,Nat.mul_comm]

end Main

end ConvexUnfolding.SectionG.AllMaskCount
