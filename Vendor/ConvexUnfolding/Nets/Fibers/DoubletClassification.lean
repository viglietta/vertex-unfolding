module

public import ConvexUnfolding.Nets.Fibers.SourcePatchCuts
public import ConvexUnfolding.Formula.CountingSimplePadding

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Doublet routings for lifted owner words (Lemma 3.6, items 3-4)

For the padded instance (`N = 3r` sources, owner word the lifted word
`CountingPadding.owners (CountingSimplePadding.liftBits ss)`, i.e. triples
`(0,0,1)` or `(0,1,1)` of the design notes Lemma 3.3), this module
classifies every source cut pattern, for every `r`:

* `pinned_bits`: the owner word forces the five labels of each padded triple
  whose endpoints have different owners to be retained (from Lemma 3.6.2);
* `pinned_block_run` / `three_doublet_trees`: the remaining four labels admit
  exactly three tree patterns: the two good routings `goodBlock s false/true`
  and the excluded routing `badBlock s` (cuts `{UL,RU}`); each needs the
  singleton spoke cut (finite `decide` on one 9-bit gadget);
* `lifted_cut_classification`: a three-root cut forest with this owner word and
  no `badBlock` is exactly `srcWord ss beta`, `beta = betaOf r S`;
* `srcWord_patchTree`: conversely every `srcWord ss beta` is a source-patch
  spanning tree; `sigmaOf`/`betaOf` invert `srcWord`.

The general fan classification of Lemma 3.6.3 for runs
longer than two is not formalized (it is not needed: Lemma 3.3 bounds runs by two).
-/

@[expose] public section

namespace ConvexUnfolding.SectionG.DoubletClassification

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
  ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.SourcePatchCuts
  ConvexUnfolding.CountingSimplePadding

/-- The nine source-internal labels of padded triple `t` (sources `3t,3t+1,3t+2`,
each `(rung, X0-spoke, X1-spoke)`) after the owner word pins the five labels whose
endpoints have different owners. For `s = true` (owners `0,0,1`) the doublet is
`U=A_{3t}`, `L=A_{3t+1}`, root `R=X0`, singleton `Sg=A_{3t+2}`; for `s = false`
(owners `0,1,1`) it is `U=A_{3t+1}`, `L=A_{3t+2}`, `R=X1`, `Sg=A_{3t}`. The free
bits are the retained bits of `RU`, `UL`, `RL` and of the singleton spoke `R'Sg`. -/
def pinned (s ru ul rl sg : Bool) : List Bool :=
  if s then [true,ru,true,ul,rl,true,true,true,sg]
  else [true,sg,true,true,true,ru,ul,true,rl]

/-- Positions of a block that the owner word pins to `true`. -/
def pinnedPos (s : Bool) (j : Nat) : Bool :=
  if s then j=0 || j=2 || j=5 || j=6 || j=7 else j=0 || j=2 || j=3 || j=4 || j=7

/-- The good routing `beta`: cuts `{RU,RL}` for `beta = false`, `{UL,RL}` for
`beta = true`, and the singleton spoke `R'Sg` in both cases. -/
def goodBlock (s beta : Bool) : List Bool := pinned s beta (!beta) false false

/-- The excluded routing: cuts `{UL,RU}` and `R'Sg`. -/
def badBlock (s : Bool) : List Bool := pinned s false false true false

/-- **Lemma 3.6.4 for a padded triple, with the automaton.** Starting from any
state, a pinned block ends in the tree state `sf` only from `sf`, and only for
the three doublet trees; all three do. -/
theorem pinned_block_run : ∀(s ru ul rl sg : Bool) (st : St),
    runFrom st (pinned s ru ul rl sg)=.sf →
      st=.sf ∧ (pinned s ru ul rl sg=goodBlock s false ∨ pinned s ru ul rl sg=goodBlock s true ∨
        pinned s ru ul rl sg=badBlock s) := by
  intro s ru ul rl sg st
  cases s <;> cases ru <;> cases ul <;> cases rl <;> cases sg <;> cases st <;> decide

theorem three_doublet_trees : ∀s : Bool,
    runFrom .sf (goodBlock s false)=.sf ∧ runFrom .sf (goodBlock s true)=.sf ∧
    runFrom .sf (badBlock s)=.sf ∧ goodBlock s false≠goodBlock s true ∧
    goodBlock s false≠badBlock s ∧ goodBlock s true≠badBlock s := by decide

/-- Source mask of the forward map: one good block per padded triple. -/
def srcWord : List Bool → List Bool → List Bool
  | s::ss, b::bs => goodBlock s b ++ srcWord ss bs
  | _, _ => []

theorem srcWord_length (ss bs : List Bool) (h : bs.length=ss.length) :
    (srcWord ss bs).length=9*ss.length := by
  induction ss generalizing bs with
  | nil => cases bs <;> rfl
  | cons s ss ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [srcWord,List.length_append,List.length_cons]
      rw [ih bs (by simpa using h)]
      cases s <;> cases b <;> simp [goodBlock,pinned] <;> omega

theorem block_length (s ru ul rl sg : Bool) : (pinned s ru ul rl sg).length=9 := by
  cases s <;> rfl

theorem runFrom_dead : ∀(S : List Bool), runFrom .dead S=.dead
  | a::b::c::rest => by simp only [runFrom,step]; exact runFrom_dead rest
  | [] => rfl
  | [_] => rfl
  | [_,_] => rfl

/-- Extraction of the old selector: `RL` of a `s=true` block is cut, and
position `4` of a `s=false` block is pinned. -/
def sigmaOf : Nat → List Bool → List Bool
  | 0, _ => []
  | r+1, S => (!bit S 4)::sigmaOf r (S.drop 9)

/-- Extraction of the routing bit: the retained bit of `RU`. -/
def betaOf : Nat → List Bool → List Bool
  | 0, _ => []
  | r+1, S => (if bit S 4 then bit S 5 else bit S 1)::betaOf r (S.drop 9)

theorem goodBlock_drop (s b : Bool) (rest : List Bool) : (goodBlock s b++rest).drop 9=rest := by
  cases s <;> cases b <;> rfl

theorem bit_goodBlock (s b : Bool) (rest : List Bool) (j : Nat) (hj : j<9) :
    bit (goodBlock s b++rest) j=(goodBlock s b).getD j false := by
  unfold bit
  have hl : j<(goodBlock s b).length := by rw [goodBlock,block_length]; exact hj
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hl]

theorem sigmaOf_srcWord (ss bs : List Bool) (h : bs.length=ss.length) :
    sigmaOf ss.length (srcWord ss bs)=ss := by
  induction ss generalizing bs with
  | nil => rfl
  | cons s ss ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons,sigmaOf,srcWord]
      rw [goodBlock_drop,ih bs (by simpa using h),bit_goodBlock s b _ 4 (by omega)]
      cases s <;> cases b <;> rfl

theorem betaOf_srcWord (ss bs : List Bool) (h : bs.length=ss.length) :
    betaOf ss.length (srcWord ss bs)=bs := by
  induction ss generalizing bs with
  | nil => cases bs with
    | nil => rfl
    | cons _ _ => simp at h
  | cons s ss ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons,betaOf,srcWord]
      rw [goodBlock_drop,ih bs (by simpa using h),bit_goodBlock s b _ 4 (by omega),
        bit_goodBlock s b _ 5 (by omega),bit_goodBlock s b _ 1 (by omega)]
      cases s <;> cases b <;> rfl

theorem run_srcWord (ss bs : List Bool) (h : bs.length=ss.length) :
    runFrom .sf (srcWord ss bs)=.sf := by
  induction ss generalizing bs with
  | nil => cases bs <;> rfl
  | cons s ss ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [srcWord]
      rw [runFrom_append .sf 3 _ _ (by rw [goodBlock,block_length])]
      have := (three_doublet_trees s)
      cases b
      · rw [this.1]; exact ih bs (by simpa using h)
      · rw [this.2.1]; exact ih bs (by simpa using h)

/-- **Forward half of Lemma 3.6 for lifted owner words**: every good routing of
every padded triple gives a dual spanning tree of the source patch. -/
theorem srcWord_patchTree (ss bs : List Bool) (h : bs.length=ss.length) :
    PatchTree (3*ss.length) (srcWord ss bs) := by
  have hl : (srcWord ss bs).length=3*(3*ss.length) := by rw [srcWord_length ss bs h]; omega
  exact (patchTree_iff_run _ _ hl).mpr (run_srcWord ss bs h)


theorem betaOf_length (r : Nat) (S : List Bool) : (betaOf r S).length=r := by
  induction r generalizing S with
  | zero => rfl
  | succ r ih => simp [betaOf,ih]

theorem sigmaOf_length (r : Nat) (S : List Bool) : (sigmaOf r S).length=r := by
  induction r generalizing S with
  | zero => rfl
  | succ r ih => simp [sigmaOf,ih]

theorem pinned_of_bits (s : Bool) (B : List Bool) (hl : B.length=9)
    (h : ∀j, j<9 → pinnedPos s j=true → B.getD j false=true) :
    ∃ru ul rl sg, B=pinned s ru ul rl sg := by
  match B, hl with
  | [b0,b1,b2,b3,b4,b5,b6,b7,b8], _ =>
    have h0 := h 0 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
    have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega)
    have h7 := h 7 (by omega)
    cases s
    · simp [pinnedPos] at h0 h2 h3 h4 h7
      subst h0 h2 h3 h4 h7
      exact ⟨b5,b6,b8,b1,rfl⟩
    · simp [pinnedPos] at h0 h2 h5 h6 h7
      subst h0 h2 h5 h6 h7
      exact ⟨b1,b3,b4,b8,rfl⟩

theorem bit_drop (S : List Bool) (n j : Nat) : bit (S.drop n) j=bit S (n+j) := by
  unfold bit; simp [List.getD_eq_getElem?_getD]

/-- Local classification, by induction on the padded triples. -/
theorem classify_local : ∀(ss S : List Bool) (st : St), S.length=9*ss.length →
    (∀t, t<ss.length → ∀j, j<9 → pinnedPos (ss.getD t false) j=true → bit S (9*t+j)=true) →
    (∀t, t<ss.length → (S.drop (9*t)).take 9≠badBlock (ss.getD t false)) →
    runFrom st S=.sf → (ss≠[] → st=.sf) ∧ S=srcWord ss (betaOf ss.length S)
  | [], S, st, hl, _, _, hr => by
    have : S=[] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this; exact ⟨fun h => absurd rfl h,rfl⟩
  | s::ss, S, st, hl, hp, hb, hr => by
    have hS : S=S.take 9++S.drop 9 := (List.take_append_drop _ _).symm
    have hBl : (S.take 9).length=9 := by simp; simp at hl; omega
    obtain ⟨ru,ul,rl,sg,hB⟩ := pinned_of_bits s (S.take 9) hBl (by
      intro j hj hpj
      have := hp 0 (by simp) j hj (by simpa using hpj)
      unfold bit at this
      simpa [List.getD_eq_getElem?_getD,List.getElem?_take,hj] using this)
    have hRl : (S.drop 9).length=9*ss.length := by simp; simp at hl; omega
    have hrun : runFrom (runFrom st (S.take 9)) (S.drop 9)=.sf := by
      rw [←runFrom_append st 3 _ _ (by rw [hBl]),←hS]; exact hr
    have ih := classify_local ss (S.drop 9) _ hRl (by
        intro t ht j hj hpj
        rw [bit_drop,show 9+(9*t+j)=9*(t+1)+j by omega]
        exact hp (t+1) (by simp; omega) j hj (by simpa using hpj))
      (by
        intro t ht
        rw [List.drop_drop,show 9+9*t=9*(t+1) by omega]
        simpa using hb (t+1) (by simp; omega)) hrun
    have hst : runFrom st (S.take 9)=.sf := by
      by_cases hss : ss=[]
      · subst hss
        have : S.drop 9=[] := List.eq_nil_of_length_eq_zero (by simpa using hRl)
        rw [this] at hrun; exact hrun
      · exact ih.1 hss
    rw [hB] at hst
    obtain ⟨hst0,hcase⟩ := pinned_block_run s ru ul rl sg st hst
    have hnb : pinned s ru ul rl sg≠badBlock s := by
      have := hb 0 (by simp); rw [←hB]; simpa using this
    have hgood : ∃beta, S.take 9=goodBlock s beta := by
      rcases hcase with h|h|h
      · exact ⟨false,hB.trans h⟩
      · exact ⟨true,hB.trans h⟩
      · exact absurd h hnb
    obtain ⟨beta,hg⟩ := hgood
    refine ⟨fun _ => hst0,?_⟩
    have hS' : S=goodBlock s beta++S.drop 9 := by rw [←hg]; exact hS
    have hbeta : betaOf (s::ss).length S=beta::betaOf ss.length (S.drop 9) := by
      simp only [List.length_cons,betaOf]
      congr 1
      rw [hS',bit_goodBlock s beta _ 4 (by omega),bit_goodBlock s beta _ 5 (by omega),
        bit_goodBlock s beta _ 1 (by omega)]
      cases s <;> cases beta <;> rfl
    rw [hbeta,srcWord,←ih.2]; exact hS'

theorem liftBits_getD (ss : List Bool) (t j : Nat) (ht : t<ss.length) (hj : j<3) :
    (liftBits ss).getD (3*t+j) false=[true,ss.getD t false,false].getD j false := by
  induction ss generalizing t with
  | nil => simp at ht
  | cons s ss ih =>
    cases t with
    | zero =>
      rw [liftBits_cons]
      have : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases this with rfl|rfl|rfl <;> rfl
    | succ t =>
      rw [liftBits_cons,show 3*(t+1)+j=(3*t+j)+3 by omega]
      have := ih t (by simp at ht; omega)
      simpa [List.getD_eq_getElem?_getD] using this

theorem owners_getD (bs : List Bool) (i : Nat) (hi : i<bs.length) :
    (CountingPadding.owners bs).getD i 0=CountingPadding.owner (bs.getD i false) := by
  simp [CountingPadding.owners,List.getD_eq_getElem?_getD,hi]

theorem liftBits_length' (ss : List Bool) : (liftBits ss).length=3*ss.length := liftBits_length ss

theorem ownerLabel_ge (o : List Nat) (u : Nat) (h : 3≤u) : ownerLabel o u=o.getD (u-3) 0 := by
  unfold ownerLabel; split
  · omega
  · rfl

theorem lifted_label (ss : List Bool) (t j : Nat) (ht : t<ss.length) (hj : j<3) :
    ownerLabel (CountingPadding.owners (liftBits ss)) (3+(3*t+j))=
      CountingPadding.owner ([true,ss.getD t false,false].getD j false) := by
  rw [ownerLabel_ge _ _ (by omega),show 3+(3*t+j)-3=3*t+j by omega,
    owners_getD _ _ (by rw [liftBits_length]; omega),liftBits_getD ss t j ht hj]

theorem lifted_label_prev (ss : List Bool) (t : Nat) (ht : t<ss.length) :
    ownerLabel (CountingPadding.owners (liftBits ss)) (2+(3*t+0))≠0 := by
  cases t with
  | zero => simp [ownerLabel]
  | succ t =>
    rw [show 2+(3*(t+1)+0)=3+(3*t+2) by omega,lifted_label ss t 2 (by omega) (by omega)]
    simp [CountingPadding.owner]

/-- The owner word pins five labels of every padded triple. -/
theorem pinned_bits (ss S : List Bool) (h3 : ThreeRootCut (3*ss.length) S)
    (ho : IsOwnerWord (3*ss.length) S (CountingPadding.owners (liftBits ss))) :
    ∀t, t<ss.length → ∀j, j<9 → pinnedPos (ss.getD t false) j=true → bit S (9*t+j)=true := by
  intro t ht j hj hpj
  cases hb : bit S (9*t+j) with
  | true => rfl
  | false =>
    exfalso
    have edge : ∀i k, i<3*ss.length → k<3 → 3*i+k=9*t+j →
        ownerLabel (CountingPadding.owners (liftBits ss)) (primEnds i k).1 =
          ownerLabel (CountingPadding.owners (liftBits ss)) (primEnds i k).2 := by
      intro i k hi hk he
      exact cut_respects_owner h3 ho (cut_label_edge hi hk (by rw [he]; exact hb))
    have L := lifted_label ss t
    have P := lifted_label_prev ss t ht
    have j9 : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
    generalize ss.getD t false=s at hpj L
    rcases j9 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have e := edge (3*t+0) 0 (by omega) (by omega) (by omega)
      change ownerLabel _ (2+(3*t+0))=ownerLabel _ (3+(3*t+0)) at e
      rw [L 0 ht (by omega)] at e; simp [CountingPadding.owner] at e; exact P e
    · cases s <;> simp [pinnedPos] at hpj
    · have e := edge (3*t+0) 2 (by omega) (by omega) (by omega)
      change ownerLabel _ 1=ownerLabel _ (3+(3*t+0)) at e
      rw [L 0 ht (by omega)] at e; simp [CountingPadding.owner,ownerLabel] at e
    · have e := edge (3*t+1) 0 (by omega) (by omega) (by omega)
      change ownerLabel _ (2+(3*t+1))=ownerLabel _ (3+(3*t+1)) at e
      rw [show 2+(3*t+1)=3+(3*t+0) by omega,L 0 ht (by omega),L 1 ht (by omega)] at e
      cases s <;> simp [pinnedPos] at hpj <;> simp [CountingPadding.owner] at e
    · have e := edge (3*t+1) 1 (by omega) (by omega) (by omega)
      change ownerLabel _ 0=ownerLabel _ (3+(3*t+1)) at e
      rw [L 1 ht (by omega)] at e
      cases s <;> simp [pinnedPos] at hpj <;> simp [CountingPadding.owner,ownerLabel] at e
    · have e := edge (3*t+1) 2 (by omega) (by omega) (by omega)
      change ownerLabel _ 1=ownerLabel _ (3+(3*t+1)) at e
      rw [L 1 ht (by omega)] at e
      cases s <;> simp [pinnedPos] at hpj <;> simp [CountingPadding.owner,ownerLabel] at e
    · have e := edge (3*t+2) 0 (by omega) (by omega) (by omega)
      change ownerLabel _ (2+(3*t+2))=ownerLabel _ (3+(3*t+2)) at e
      rw [show 2+(3*t+2)=3+(3*t+1) by omega,L 1 ht (by omega),L 2 ht (by omega)] at e
      cases s <;> simp [pinnedPos] at hpj <;> simp [CountingPadding.owner] at e
    · have e := edge (3*t+2) 1 (by omega) (by omega) (by omega)
      change ownerLabel _ 0=ownerLabel _ (3+(3*t+2)) at e
      rw [L 2 ht (by omega)] at e; simp [CountingPadding.owner,ownerLabel] at e
    · cases s <;> simp [pinnedPos] at hpj

/-- **Lemma 3.6 (items 3-4) for lifted owner words, all `r`.** If the cut set is a
three-root forest whose owner word is the lifted word of `ss`, and no doublet has
the cut pattern `{UL,RU}`, then the source mask is `srcWord ss beta` with `beta`
read off by `betaOf`. -/
theorem lifted_cut_classification (ss S : List Bool) (hS : S.length=9*ss.length)
    (h3 : ThreeRootCut (3*ss.length) S)
    (ho : IsOwnerWord (3*ss.length) S (CountingPadding.owners (liftBits ss)))
    (hbad : ∀t, t<ss.length → (S.drop (9*t)).take 9≠badBlock (ss.getD t false)) :
    S=srcWord ss (betaOf ss.length S) := by
  have hrun := (threeRootCut_iff_run _ S (by rw [hS]; omega)).mp h3
  exact (classify_local ss S .sf hS (pinned_bits ss S h3 ho) hbad hrun).2

end ConvexUnfolding.SectionG.DoubletClassification
