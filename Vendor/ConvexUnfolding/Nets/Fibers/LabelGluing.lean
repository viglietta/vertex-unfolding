module

public import ConvexUnfolding.Nets.Fibers.SourcePatchDual

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Label partition and gluing (Lemmas 3.4 and 3.7)

The design notes, Lemmas 3.4 and 3.7, on an
abstract full dual graph whose source part is the actual source patch of
`ConvexUnfolding.Nets.Fibers.SourcePatchDual` and whose exterior part is arbitrary data.

Proved here, for every `N ≥ 1` and every exterior data:

* `masks_as_pairs` (Lemma 3.4): under a label partition of the sorted label list,
  restriction to (exterior part, source part) and gluing are inverse bijections.
* `gluing` (Lemma 3.7): for an exterior satisfying the decoded-forest tests
  (`DecodedForest`: D1 and D5-D7), the glued mask is a dual spanning tree of the
  whole mesh iff the source part is a dual spanning tree of the source patch.

These enter the all-mask theorem as named hypotheses.
-/

@[expose] public section

namespace ConvexUnfolding.SectionG.LabelGluing

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
  ConvexUnfolding.SectionG.SourcePatchDual

/-! ### Lemma 3.4: masks as pairs (exterior part, source part) -/

/-- The sorted label list of the body: position `p < nE` carries exterior label
`x < nX` (`.inl x`) or source-internal label `j < nS` (`.inr j`). -/
def LabelPartition (nE nX nS : Nat) (extPos srcPos : Nat → Nat)
    (posLabel : Nat → Sum Nat Nat) : Prop :=
  (∀x, x<nX → extPos x<nE ∧ posLabel (extPos x)=.inl x) ∧
  (∀j, j<nS → srcPos j<nE ∧ posLabel (srcPos j)=.inr j) ∧
  (∀p, p<nE → match posLabel p with
    | .inl x => x<nX ∧ extPos x=p
    | .inr j => j<nS ∧ srcPos j=p)

/-- Exterior part of a mask, in the order of the exterior labels (`mask_of`). -/
def extPart (nX : Nat) (extPos : Nat → Nat) (m : List Bool) : List Bool :=
  List.ofFn (fun x : Fin nX => bit m (extPos x.val))

/-- Source-internal part of a mask, in the order `3i+k` of `ConvexUnfolding.Nets.Fibers.SourcePatchDual`. -/
def srcPart (nS : Nat) (srcPos : Nat → Nat) (m : List Bool) : List Bool :=
  List.ofFn (fun j : Fin nS => bit m (srcPos j.val))

/-- The mask with the given exterior and source parts, in the sorted label order. -/
def glue (nE : Nat) (posLabel : Nat → Sum Nat Nat) (e s : List Bool) : List Bool :=
  List.ofFn (fun p : Fin nE => match posLabel p.val with
    | .inl x => bit e x
    | .inr j => bit s j)

theorem bit_ofFn {n : Nat} (f : Fin n → Bool) (i : Nat) (hi : i<n) :
    bit (List.ofFn f) i=f ⟨i,hi⟩ := by
  unfold bit; simp [List.getD_eq_getElem?_getD,hi]

theorem list_ext_bit {a b : List Bool} (hl : a.length=b.length)
    (h : ∀i, i<a.length → bit a i=bit b i) : a=b := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  unfold bit at this
  simpa [List.getD_eq_getElem?_getD,h1,h2] using this

section Partition
variable {nE nX nS : Nat} {extPos srcPos : Nat → Nat} {posLabel : Nat → Sum Nat Nat}

theorem extPart_glue (hL : LabelPartition nE nX nS extPos srcPos posLabel) (e s : List Bool)
    (he : e.length=nX) : extPart nX extPos (glue nE posLabel e s)=e := by
  apply list_ext_bit (by simp [extPart,he])
  intro x hx
  have hx' : x<nX := by simpa [extPart] using hx
  obtain ⟨hp,hl⟩ := hL.1 x hx'
  rw [extPart,bit_ofFn _ x hx',glue,bit_ofFn _ _ hp]
  simp only [hl]

theorem srcPart_glue (hL : LabelPartition nE nX nS extPos srcPos posLabel) (e s : List Bool)
    (hs : s.length=nS) : srcPart nS srcPos (glue nE posLabel e s)=s := by
  apply list_ext_bit (by simp [srcPart,hs])
  intro j hj
  have hj' : j<nS := by simpa [srcPart] using hj
  obtain ⟨hp,hl⟩ := hL.2.1 j hj'
  rw [srcPart,bit_ofFn _ j hj',glue,bit_ofFn _ _ hp]
  simp only [hl]

theorem glue_parts (hL : LabelPartition nE nX nS extPos srcPos posLabel) (m : List Bool)
    (hm : m.length=nE) : glue nE posLabel (extPart nX extPos m) (srcPart nS srcPos m)=m := by
  apply list_ext_bit (by simp [glue,hm])
  intro p hp
  have hp' : p<nE := by simpa [glue] using hp
  rw [glue,bit_ofFn _ p hp']
  have h3 := hL.2.2 p hp'
  split
  · next x hx =>
    rw [hx] at h3; obtain ⟨hxl,hxp⟩ := h3
    rw [extPart,bit_ofFn _ x hxl,hxp]
  · next j hj =>
    rw [hj] at h3; obtain ⟨hjl,hjp⟩ := h3
    rw [srcPart,bit_ofFn _ j hjl,hjp]

/-- **Lemma 3.4.** Masks of the sorted label list correspond bijectively to pairs
(exterior part, source part), by restriction and gluing. -/
theorem masks_as_pairs (hL : LabelPartition nE nX nS extPos srcPos posLabel) :
    (∀e s, e.length=nX → s.length=nS →
      extPart nX extPos (glue nE posLabel e s)=e ∧ srcPart nS srcPos (glue nE posLabel e s)=s ∧
      (glue nE posLabel e s).length=nE) ∧
    (∀m, m.length=nE → glue nE posLabel (extPart nX extPos m) (srcPart nS srcPos m)=m) :=
  ⟨fun e s he hs => ⟨extPart_glue hL e s he,srcPart_glue hL e s hs,by simp [glue]⟩,
   fun m hm => glue_parts hL m hm⟩

end Partition

/-! ### Lemma 3.7: gluing a decoded exterior to a source tree -/

/-- The source face of port `c`: port `(0,1)` (`c=0`) at the terminal face `2N`,
port `(1,2)` (`c=1`) at the wide face `1 = (X1,X2,A_0)`, port `(0,2)` (`c=2`) at the
wide face `0 = (X2,X0,A_0)`. -/
def portFace (N c : Nat) : Nat := if c=0 then 2*N else if c=1 then 1 else 0

/-- Constructor incidences of the full dual graph (Section 1.3 and F6): faces
`0..2N` are the source faces, `2N+1 .. 2N+nQ` the source-free faces; exterior
label `x < nX` joins the faces `extEnds x`; the three ports `port c` join
`portFace N c` to the source-free face `portOuter c`; every other exterior label
joins two source-free faces. -/
def FrameIncidence (N nQ nX : Nat) (extEnds : Nat → Nat × Nat) (port portOuter : Nat → Nat) :
    Prop :=
  (∀c, c<3 → port c<nX ∧ Joins (extEnds (port c)) (portFace N c) (portOuter c) ∧
    2*N+1≤portOuter c ∧ portOuter c<2*N+1+nQ) ∧
  (∀x, x<nX → (∀c, c<3 → x≠port c) →
    2*N+1≤(extEnds x).1 ∧ (extEnds x).1<2*N+1+nQ ∧ 2*N+1≤(extEnds x).2 ∧ (extEnds x).2<2*N+1+nQ)

/-- Retained non-port exterior hinges. -/
def InnerAdj (nX : Nat) (extEnds : Nat → Nat × Nat) (port : Nat → Nat) (e : List Bool)
    (u v : Nat) : Prop :=
  ∃x, x<nX ∧ bit e x=true ∧ (∀c, c<3 → x≠port c) ∧ Joins (extEnds x) u v

/-- Tests D1 and D5-D7 of `decode`, in the form used by Lemma 3.7: the three ports
are retained, `|e| = nQ`, and the source-free faces split into three classes
`comp = 0,1,2`, preserved by retained non-port hinges, class `c` containing the
outer face of port `c` and every face of class `c` reaching it. (With the count
this is exactly a forest with three components separating the port faces.) -/
def DecodedForest (N nQ nX : Nat) (extEnds : Nat → Nat × Nat) (port portOuter : Nat → Nat)
    (e : List Bool) : Prop :=
  e.length=nX ∧ (∀c, c<3 → bit e (port c)=true) ∧ e.count true=nQ ∧
  ∃comp : Nat → Nat,
    (∀x, x<nX → bit e x=true → (∀c, c<3 → x≠port c) → comp (extEnds x).1=comp (extEnds x).2) ∧
    (∀c, c<3 → comp (portOuter c)=c) ∧
    (∀q, 2*N+1≤q → q<2*N+1+nQ →
      comp q<3 ∧ Reach (InnerAdj nX extEnds port e) (portOuter (comp q)) q)

/-- Retained hinges of the whole mesh: exterior part `e`, source part `s`. -/
def FullAdj (N nX : Nat) (extEnds : Nat → Nat × Nat) (e s : List Bool) (u v : Nat) : Prop :=
  (∃x, x<nX ∧ bit e x=true ∧ Joins (extEnds x) u v) ∨ GAdj N s u v

/-- Condition 1 of `check_mask`: a dual spanning tree of all `2N+1+nQ` faces. -/
def FullTree (N nQ nX : Nat) (extEnds : Nat → Nat × Nat) (e s : List Bool) : Prop :=
  e.count true+s.count true+1=2*N+1+nQ ∧
  ∀f, f<2*N+1+nQ → Reach (FullAdj N nX extEnds e s) 0 f

theorem gadj_bound {N : Nat} {s : List Bool} {u v : Nat} (h : GAdj N s u v) : u≤2*N ∧ v≤2*N := by
  obtain ⟨i,k,hi,hk,_,hj⟩ := h
  unfold Joins patchEnds ladderEnds top at hj
  repeat' split at hj
  all_goals omega

/-- **Lemma 3.7 (gluing), for every `N ≥ 1`.** For a decoded exterior `e`, the
mask with parts `(e,s)` is a dual spanning tree of the whole mesh iff `s` is a
dual spanning tree of the source patch. -/
theorem gluing {N nQ nX : Nat} {extEnds : Nat → Nat × Nat} {port portOuter : Nat → Nat}
    (hN : 1≤N) (hF : FrameIncidence N nQ nX extEnds port portOuter) {e s : List Bool}
    (hd : DecodedForest N nQ nX extEnds port portOuter e) (hs : s.length=3*N) :
    FullTree N nQ nX extEnds e s ↔ PatchTree N s := by
  obtain ⟨_,hports,hcount,comp,hcomp,hpc,hreach⟩ := hd
  have hpf : ∀c, c<3 → portFace N c≤2*N := by intro c _; unfold portFace; split <;> (try split) <;> omega
  constructor
  · rintro ⟨hc,hconn⟩
    refine ⟨hs,by omega,fun f hf => ?_⟩
    let pi : Nat → Nat := fun u => if u≤2*N then u else portFace N (comp u)
    have hpi : ∀u v, FullAdj N nX extEnds e s u v → GAdj N s (pi u) (pi v) ∨ pi u=pi v := by
      rintro u v (⟨x,hx,hb,hj⟩|h)
      · right
        by_cases hpx : ∃c, c<3 ∧ x=port c
        · obtain ⟨c,hc3,rfl⟩ := hpx
          obtain ⟨_,hj',ho1,_⟩ := hF.1 c hc3
          have hp := hpf c hc3
          have hq : ¬portOuter c≤2*N := by omega
          have hcq := hpc c hc3
          unfold Joins at hj hj'
          rcases hj' with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rcases hj with ⟨h3,h4⟩|⟨h3,h4⟩
          all_goals first
            | (exfalso; omega)
            | (simp only [pi]; rw [←h3,←h4,h1,h2]; simp [hp,hq,hcq])
            | (simp only [pi]; rw [←h3,←h4,h1,h2]; simp [hp,hq,hcq])
        · have hnp : ∀c, c<3 → x≠port c := fun c hc he => hpx ⟨c,hc,he⟩
          obtain ⟨a1,a2,a3,a4⟩ := hF.2 x hx hnp
          have hce := hcomp x hx hb hnp
          unfold Joins at hj
          rcases hj with ⟨h1,h2⟩|⟨h1,h2⟩
          · simp only [pi]; rw [←h1,←h2]
            simp [show ¬(extEnds x).1≤2*N by omega,show ¬(extEnds x).2≤2*N by omega,hce]
          · simp only [pi]; rw [←h1,←h2]
            simp [show ¬(extEnds x).1≤2*N by omega,show ¬(extEnds x).2≤2*N by omega,hce]
      · have hb := gadj_bound h
        left; simp only [pi,hb.1,hb.2,↓reduceIte]; exact h
    have := reach_image pi hpi (hconn f (by omega))
    simpa [pi,show f≤2*N from hf] using this
  · rintro ⟨_,hc,hconn⟩
    refine ⟨by omega,fun f hf => ?_⟩
    have hsub : ∀u v, GAdj N s u v → FullAdj N nX extEnds e s u v := fun u v h => Or.inr h
    by_cases hp : f≤2*N
    · exact reach_mono hsub (hconn f hp)
    · obtain ⟨hc3,hr⟩ := hreach f (by omega) hf
      have hr' : Reach (FullAdj N nX extEnds e s) (portOuter (comp f)) f :=
        reach_mono (fun u v ⟨x,hx,hb,_,hj⟩ => Or.inl ⟨x,hx,hb,hj⟩) hr
      obtain ⟨hpl,hj,_,_⟩ := hF.1 (comp f) hc3
      have hport : FullAdj N nX extEnds e s (portFace N (comp f)) (portOuter (comp f)) :=
        Or.inl ⟨port (comp f),hpl,hports _ hc3,hj⟩
      exact reach_trans (reach_mono hsub (hconn _ (hpf _ hc3))) (reach_trans (reach_single hport) hr')

end ConvexUnfolding.SectionG.LabelGluing
