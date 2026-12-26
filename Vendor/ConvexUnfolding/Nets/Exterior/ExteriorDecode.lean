module

public import ConvexUnfolding.Nets.Exterior.ExteriorMesh

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `decode` of the exterior blueprint, and `hDecode`

A Lean definition `decode N` of the Python
`ExteriorBlueprint.decode`,
tests D1-D7 of the design notes Section 1.5 in the Python order, on the
actual mesh of `ExteriorMesh`, and `extAccept N acc = decode N && acc`.

Python `tree_parts` (union-find; `None` on a cycle) is realised by `treeParts`:
min-label relaxation for 1797 sweeps, then the result is used only when the labels
are stable on every selected pair and `#pairs + #components = #faces` (the forest
condition); the number of components is the number of faces that are their own label.

Proved here:

* `decode_sound`: for every `N ≥ 1` and every mask `e`, `decode N e = true` implies
  `DecodedForest N 1797 2697 (extEnds N) (port N) (portOuter N) e`, the hypothesis of
  Lemma 3.7. This discharges `hDecode` of `AllMaskCount.all_mask_count` for
  `extAcc = extAccept N acc`, whatever the geometric test `acc` is. The proof uses
  D1 (ports retained), D5 (ports in distinct upper trees), D6 (one rim per lower tree),
  D7 (three trees, `|e| = 1797`) and the exact incidences of `ExteriorMesh`; D2-D4
  are part of the definition but are not needed.
* small kernel checks: 36 compulsory edges containing the ports, the baseline rows,
  the guard and baseline disk sizes (Python's assertions), port faces upper.

* that 1797 sweeps always stabilise the labelling (so that `decode` never rejects a
  mask that Python accepts because of an unstable labelling); and the equivalence
  of the forest test with Python's union-find cycle detection. Neither is needed for
  `decode_sound`, but both are needed to identify `decode` with the Python function;
* `accepts_exterior` (tests X1, X2: flat cross-assembly contacts, first-order rows at
  the selected reliefs, and non-overlap of the two developed fixed assemblies) is
  NOT defined here; it is the parameter `acc`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionC ConvexUnfolding.SectionG
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
  ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionG.ReachTools ConvexUnfolding.SectionG.LabelGluing
  ConvexUnfolding.SectionG.SourcePatchDual

/-! ### Component labelling (the role of Python `tree_parts`) -/

/-- Undirected adjacency of a list of face pairs. -/
def Adj (es : List (Nat × Nat)) (u v : Nat) : Prop := (u,v)∈es ∨ (v,u)∈es

theorem adj_symm (es : List (Nat × Nat)) : ∀ u v, Adj es u v → Adj es v u := by
  intro u v h; unfold Adj at *; exact h.symm

/-- Current label of face `q` (itself if unset). -/
def labAt (lab : List Nat) (q : Nat) : Nat := lab.getD q q

/-- Relax one pair: both ends receive the smaller label. -/
def relax (lab : List Nat) (p : Nat × Nat) : List Nat :=
  let m := min (labAt lab p.1) (labAt lab p.2)
  (lab.set p.1 m).set p.2 m

def sweep (es : List (Nat × Nat)) (lab : List Nat) : List Nat := es.foldl relax lab

def sweeps (es : List (Nat × Nat)) : Nat → List Nat → List Nat
  | 0, lab => lab
  | k+1, lab => sweeps es k (sweep es lab)

/-- Labels after `n` sweeps from the identity labelling of faces `0..n-1`. -/
def labels (n : Nat) (es : List (Nat × Nat)) : List Nat := sweeps es n (List.range n)

/-- Every label is reachable: the invariant of the relaxation. -/
def LabInv (es : List (Nat × Nat)) (lab : List Nat) : Prop := ∀ q, Reach (Adj es) q (labAt lab q)

theorem labAt_set (lab : List Nat) (i m q : Nat) :
    labAt (lab.set i m) q=if q=i ∧ i<lab.length then m else labAt lab q := by
  unfold labAt
  simp only [List.getD_eq_getElem?_getD,List.getElem?_set]
  by_cases h1 : i=q
  · subst h1
    by_cases h2 : i<lab.length
    · simp [h2]
    · simp [h2]
  · simp [h1,Ne.symm h1]

theorem relax_inv (es : List (Nat × Nat)) (lab : List Nat) (p : Nat × Nat) (hp : p∈es)
    (h : LabInv es lab) : LabInv es (relax lab p) := by
  intro q
  have hu : Reach (Adj es) p.1 (min (labAt lab p.1) (labAt lab p.2)) := by
    rcases Nat.le_total (labAt lab p.1) (labAt lab p.2) with hle|hle
    · rw [Nat.min_eq_left hle]; exact h p.1
    · rw [Nat.min_eq_right hle]
      exact reach_trans (reach_single (Or.inl hp)) (h p.2)
  have hv : Reach (Adj es) p.2 (min (labAt lab p.1) (labAt lab p.2)) := by
    rcases Nat.le_total (labAt lab p.1) (labAt lab p.2) with hle|hle
    · rw [Nat.min_eq_left hle]
      exact reach_trans (reach_single (Or.inr hp)) (h p.1)
    · rw [Nat.min_eq_right hle]; exact h p.2
  unfold relax
  simp only
  rw [labAt_set,labAt_set]
  simp only [List.length_set]
  split
  · next hq => rw [hq.1]; exact hv
  · split
    · next hq => rw [hq.1]; exact hu
    · exact h q

theorem foldl_relax_inv (es : List (Nat × Nat)) : ∀ (ps : List (Nat × Nat)) (lab : List Nat),
    (∀ p, p∈ps → p∈es) → LabInv es lab → LabInv es (ps.foldl relax lab)
  | [], _, _, h => h
  | p::ps, lab, hs, h => by
    simp only [List.foldl_cons]
    exact foldl_relax_inv es ps _ (fun q hq => hs q (by simp [hq]))
      (relax_inv es lab p (hs p (by simp)) h)

theorem sweeps_inv (es : List (Nat × Nat)) : ∀ (k : Nat) (lab : List Nat),
    LabInv es lab → LabInv es (sweeps es k lab)
  | 0, _, h => h
  | k+1, lab, h => sweeps_inv es k _ (foldl_relax_inv es es lab (fun _ h => h) h)

theorem labels_inv (n : Nat) (es : List (Nat × Nat)) : LabInv es (labels n es) := by
  apply sweeps_inv
  intro q
  unfold labAt
  by_cases hq : q<n
  · rw [List.getD_eq_getElem?_getD,List.getElem?_range hq]; exact .refl
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simp; omega)]; exact .refl

/-- Stability: every pair has equal labels at both ends. -/
def stableB (es : List (Nat × Nat)) (lab : List Nat) : Bool :=
  es.all (fun p => labAt lab p.1==labAt lab p.2)

theorem stable_adj {es : List (Nat × Nat)} {lab : List Nat} (h : stableB es lab=true) :
    ∀ u v, Adj es u v → labAt lab u=labAt lab v := by
  intro u v huv
  have hall := List.all_eq_true.mp h
  rcases huv with h1|h1
  · simpa using hall _ h1
  · exact (by simpa using hall _ h1 : labAt lab v=labAt lab u).symm

theorem stable_reach {es : List (Nat × Nat)} {lab : List Nat} (h : stableB es lab=true) {u v : Nat}
    (hr : Reach (Adj es) u v) : labAt lab u=labAt lab v := reach_label _ (stable_adj h) hr

/-- With a stable invariant labelling, equal labels mean connected. -/
theorem reach_of_label {es : List (Nat × Nat)} {lab : List Nat} (hi : LabInv es lab) {u v : Nat}
    (he : labAt lab u=labAt lab v) : Reach (Adj es) u v := by
  have h1 := hi u
  have h2 := reach_symm (adj_symm es) (hi v)
  rw [he] at h1
  exact reach_trans h1 h2

theorem label_idem {es : List (Nat × Nat)} {lab : List Nat} (hi : LabInv es lab)
    (hs : stableB es lab=true) (q : Nat) : labAt lab (labAt lab q)=labAt lab q :=
  (stable_reach hs (hi q)).symm

/-- Pairs inside a vertex set keep reachability inside it. -/
theorem reach_inside {es : List (Nat × Nat)} {V : Nat → Bool}
    (hV : ∀ p, p∈es → V p.1=true ∧ V p.2=true) {u v : Nat} (hr : Reach (Adj es) u v) :
    u=v ∨ V v=true := by
  induction hr with
  | refl => exact Or.inl rfl
  | step _ he _ =>
    right
    rcases he with h|h
    · exact (hV _ h).2
    · exact (hV _ h).1

/-- Result of `tree_parts` on the faces `q < n` with `V q`: the labels, and the
number of components when the labelling is stable and the selected pairs form a
forest (`#pairs + #components = #faces`), else `none`. -/
def roots (n : Nat) (V : Nat → Bool) (lab : List Nat) : List Nat :=
  (List.range n).filter (fun q => V q && labAt lab q==q)

def treeParts (n : Nat) (V : Nat → Bool) (es : List (Nat × Nat)) : Option Nat :=
  let lab := labels n es
  if stableB es lab && (es.length+(roots n V lab).length==(List.range n).countP V) then
    some (roots n V lab).length else none

theorem treeParts_stable {n : Nat} {V : Nat → Bool} {es : List (Nat × Nat)} {k : Nat}
    (h : treeParts n V es=some k) : stableB es (labels n es)=true ∧ (roots n V (labels n es)).length=k := by
  unfold treeParts at h
  simp only at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true] at hc
    exact ⟨hc.1,Option.some.inj h⟩
  · simp at h

theorem mem_roots {n : Nat} {V : Nat → Bool} {lab : List Nat} {q : Nat} :
    q∈roots n V lab ↔ q<n ∧ V q=true ∧ labAt lab q=q := by
  unfold roots; simp [List.mem_filter,List.mem_range]

theorem roots_nodup (n : Nat) (V : Nat → Bool) (lab : List Nat) : (roots n V lab).Nodup :=
  List.nodup_range.filter _

/-- Three distinct members of a duplicate-free list of length three exhaust it. -/
theorem three_exhaust (l : List Nat) (hl : l.length=3) (hn : l.Nodup) (a b c : Nat)
    (ha : a∈l) (hb : b∈l) (hc : c∈l) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    ∀ x, x∈l → x=a ∨ x=b ∨ x=c := by
  match l, hl with
  | [p0,p1,p2], _ =>
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil] at hn ha hb hc
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    omega

/-! ### Fixed data of `decode` (Python `ExteriorBlueprint.__init__`) -/

/-- Python `interfaces`: edges of a coarse face list carried by exactly two of its faces. -/
def interfaces (fs : List Tri) : List (Nat × Nat) :=
  (fs.flatMap faceEdges).filter (fun d => (incid fs d).length==2)

/-- Python `required` at `N = 0`: the 15 upper coarse interfaces, the 15 lower coarse
interfaces (the inherited `macroLabels` lists the 12 upper and then the 12 lower coarse
cells) and the six rim hinges. Listed with repetitions; it has 36 distinct members. -/
def required0 : List (Nat × Nat) :=
  interfaces (FixedGuardData.macroLabels.take 12)++interfaces (FixedGuardData.macroLabels.drop 12)++
    (List.range 6).map rimEdge

/-- Python `baseline_sources`: `(root, vertex)`; the root is the first corner of the
parent cell in the inherited `baselinePlan` (Python `root=i` of cell `(i, ., .)`). -/
def baselineRows : List (Nat × Nat) :=
  FixedGuardData.baselinePlan.map (fun r => (r.address.parent.1,r.address.vertex))

/-- Vertex set of a guard (Python `mapping.values()`): its three cell corners and its
68 births `vertexStart, ..., vertexStart+67` (inherited `GuardSpec`). -/
def guardVerts (g : FixedGuardData.GuardSpec) (v : Nat) : Bool :=
  v==g.corners.1 || v==g.corners.2.1 || v==g.corners.2.2 ||
    (decide (g.vertexStart≤v) && decide (v<g.vertexStart+68))

/-- Source-free faces (local index `q < 1797`, labels at `N = 0`) of a guard disk. -/
def inGuard (g : FixedGuardData.GuardSpec) (q : Nat) : Bool :=
  decide (q<1797) && guardVerts g (F0 q).1 && guardVerts g (F0 q).2.1 && guardVerts g (F0 q).2.2

/-- Upper faces carrying the baseline vertex (Python `baseline_faces`). -/
def inBaseline (b : Nat × Nat) (q : Nat) : Bool :=
  decide (q<561) && ((F0 q).1==b.2 || (F0 q).2.1==b.2 || (F0 q).2.2==b.2)

def upperV (q : Nat) : Bool := decide (q<561)
def lowerV (q : Nat) : Bool := decide (561≤q) && decide (q<1797)
def allV (q : Nat) : Bool := decide (q<1797)

theorem required_ports : ∀ c, c<3 → portEdge c∈required0 := by
  have h : [0,1,2].all (fun c => required0.contains (portEdge c))=true := by decide +kernel
  intro c hc
  have hc' : c∈[0,1,2] := by simp; omega
  have := List.all_eq_true.mp h c hc'
  simpa using this

theorem required_count : required0.eraseDups.length=36 := by decide +kernel

theorem baselineRows_eq : baselineRows=[(0,78),(1,79),(2,148)] := by decide +kernel

theorem rims_ok : ((List.range 6).map (fun a => extEdgesLit.idxOf (rimEdge a)))=[46,113,184,229,276,47] := by
  decide +kernel

/-- Python asserts `len(ff) == 137` for each of the 13 guard disks and three faces per baseline. -/
theorem guard_sizes : FixedGuardData.guards.length=13 ∧
    FixedGuardData.guards.all (fun g => (extFaces0.filter (fun f =>
      guardVerts g f.1 && guardVerts g f.2.1 && guardVerts g f.2.2)).length==137)=true := by
  decide +kernel

theorem baseline_sizes : baselineRows.all (fun b => ((extFaces0.take 561).filter (fun f =>
    f.1==b.2 || f.2.1==b.2 || f.2.2==b.2)).length==3)=true := by
  decide +kernel

theorem port_faces_upper : ∀ c, c<3 → (I0 (portIdx c)).1<561 := by
  have h : [0,1,2].all (fun c => decide ((I0 (portIdx c)).1<561))=true := by decide +kernel
  intro c hc
  have hc' : c∈[0,1,2] := by simp; omega
  simpa using List.all_eq_true.mp h c hc'

/-! ### `decode` -/

/-- Local incidence: faces of exterior label `x` as indices into the 1797 source-free faces. -/
def locEnds (N x : Nat) : Nat × Nat := ((extEnds N x).1-(2*N+1),(extEnds N x).2-(2*N+1))

def isPortIdx (N x : Nat) : Bool := x==port N 0 || x==port N 1 || x==port N 2

/-- Python `tree_parts` input: retained non-port labels with both faces in `V`. -/
def selEdges (N : Nat) (e : List Bool) (V : Nat → Bool) : List (Nat × Nat) :=
  (List.range 2697).filterMap (fun x =>
    if bit e x && !isPortIdx N x && V (locEnds N x).1 && V (locEnds N x).2 then some (locEnds N x) else none)

/-- Bit of the exterior label `d` (given at `N = 0`); `false` if `d` is not exterior. -/
def bitEdge (N : Nat) (e : List Bool) (d : Nat × Nat) : Bool := bit e ((extEdges N).idxOf (shiftPair N d))

/-- Python `port_faces`: the source-free face at port `c`. -/
def poFace (N c : Nat) : Nat := (locEnds N (port N c)).2

def rimIdx (N a : Nat) : Nat := (extEdges N).idxOf (shiftPair N (rimEdge a))
/-- The lower face at rim hinge `a` (Python: the face of `incidence[e]` with index `>= nup`). -/
def lowerRim (N a : Nat) : Nat := (locEnds N (rimIdx N a)).2

/-- **Python `ExteriorBlueprint.decode`**, tests D1-D7 in order, on an exterior mask
given as its 2697 bits in sorted label order (`mask_of`). -/
def decode (N : Nat) (e : List Bool) : Bool :=
  -- input: a 2697-bit mask
  (e.length==2697) &&
  -- D1: all compulsory edges retained
  required0.all (fun d => bitEdge N e d) &&
  -- D2: no own-root spoke for the active baselines 0 and 1
  baselineRows.all (fun b => !(b.1==0 || b.1==1) || !bitEdge N e (edgeOf b.1 b.2)) &&
  -- D3: each guard disk is a forest with two trees
  FixedGuardData.guards.all (fun g => treeParts 1797 (inGuard g) (selEdges N e (inGuard g))==some 2) &&
  -- D4: each baseline disk is a tree
  baselineRows.all (fun b => treeParts 1797 (inBaseline b) (selEdges N e (inBaseline b))==some 1) &&
  -- D5: the upper faces form three trees, ports in different trees
  treeParts 1797 upperV (selEdges N e upperV)==some 3 &&
  (let lu := labels 1797 (selEdges N e upperV)
   labAt lu (poFace N 0)!=labAt lu (poFace N 1) && labAt lu (poFace N 0)!=labAt lu (poFace N 2) &&
   labAt lu (poFace N 1)!=labAt lu (poFace N 2)) &&
  -- D6: the lower faces form six trees, each with exactly one rim hinge
  treeParts 1797 lowerV (selEdges N e lowerV)==some 6 &&
  (let ll := labels 1797 (selEdges N e lowerV)
   (roots 1797 lowerV ll).all (fun r =>
     ((List.range 6).filter (fun a => labAt ll (lowerRim N a)==r)).length==1)) &&
  -- D7: all source-free faces form three trees, and exactly 1797 labels are retained
  treeParts 1797 allV (selEdges N e allV)==some 3 &&
  (e.count true==1797)

/-- Python `accepts_exterior` composed with `decode`: an exterior mask is accepted when
it decodes and the geometric test `acc` (X1, X2 of Section 1.5, not defined here) passes. -/
def extAccept (N : Nat) (acc : List Bool → Bool) (e : List Bool) : Bool := decode N e && acc e

/-! ### Soundness of `decode` for Lemma 3.7 -/

section Sound
variable (N : Nat)

theorem isPortIdx_false {x : Nat} (h : isPortIdx N x=false) : ∀ c, c<3 → x≠port N c := by
  intro c hc he
  unfold isPortIdx at h
  simp only [Bool.or_eq_false_iff,beq_eq_false_iff_ne] at h
  have hc' : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases hc' with rfl|rfl|rfl
  · exact h.1.1 he
  · exact h.1.2 he
  · exact h.2 he

theorem isPortIdx_of_ne {x : Nat} (h : ∀ c, c<3 → x≠port N c) : isPortIdx N x=false := by
  unfold isPortIdx
  simp only [Bool.or_eq_false_iff,beq_eq_false_iff_ne]
  exact ⟨⟨h 0 (by decide),h 1 (by decide)⟩,h 2 (by decide)⟩

theorem locEnds_nonport (x : Nat) (hx : x<2697) (hp : isPortB (E0 x)=false) : locEnds N x=I0 x := by
  unfold locEnds; rw [extEnds_nonport N x hx hp]; simp

theorem poFace_eq (hN : 1≤N) (c : Nat) (hc : c<3) : poFace N c=(I0 (portIdx c)).1 := by
  unfold poFace locEnds; rw [extEnds_port N c hN hc]; simp

theorem portOuter_eq (hN : 1≤N) (c : Nat) (hc : c<3) : portOuter N c=(I0 (portIdx c)).1+(2*N+1) := by
  unfold portOuter; rw [extEnds_port N c hN hc]

theorem mem_selEdges (e : List Bool) (V : Nat → Bool) (p : Nat × Nat) :
    p∈selEdges N e V ↔ ∃ x, x<2697 ∧ bit e x=true ∧ isPortIdx N x=false ∧
      V (locEnds N x).1=true ∧ V (locEnds N x).2=true ∧ locEnds N x=p := by
  unfold selEdges
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x,hx,h⟩
    split at h
    · next hc =>
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at hc
      exact ⟨x,List.mem_range.mp hx,hc.1.1.1,hc.1.1.2,hc.1.2,hc.2,Option.some.inj h⟩
    · simp at h
  · rintro ⟨x,hx,h1,h2,h3,h4,rfl⟩
    refine ⟨x,List.mem_range.mpr hx,?_⟩
    rw [iteT (by simp [h1,h2,h3,h4])]

/-- A selected pair comes from a retained non-port label with certificate faces. -/
theorem sel_nonport (e : List Bool) (V : Nat → Bool) (p : Nat × Nat) (hp : p∈selEdges N e V) :
    ∃ x, x<2697 ∧ bit e x=true ∧ isPortB (E0 x)=false ∧ isPortIdx N x=false ∧ p=I0 x ∧
      V (I0 x).1=true ∧ V (I0 x).2=true := by
  obtain ⟨x,hx,h1,h2,h3,h4,rfl⟩ := (mem_selEdges N e V p).mp hp
  have hnp := nonport_of_ne N x hx (isPortIdx_false N h2)
  rw [locEnds_nonport N x hx hnp] at h3 h4 ⊢
  exact ⟨x,hx,h1,hnp,h2,rfl,h3,h4⟩

/-- Conversely, a retained non-port label with both faces in `V` is selected. -/
theorem sel_of (e : List Bool) (V : Nat → Bool) (x : Nat) (hx : x<2697) (hb : bit e x=true)
    (hnp : isPortB (E0 x)=false) (hpi : isPortIdx N x=false) (h1 : V (I0 x).1=true)
    (h2 : V (I0 x).2=true) : I0 x∈selEdges N e V := by
  rw [mem_selEdges]
  refine ⟨x,hx,hb,hpi,?_,?_,locEnds_nonport N x hx hnp⟩ <;> rw [locEnds_nonport N x hx hnp] <;> assumption

theorem rimIdx_of (a x : Nat) (hx : x<2697) (he : E0 x=rimEdge a) : rimIdx N a=x := by
  unfold rimIdx
  have hn := extEdges_nodup N
  have h1 := List.Nodup.idxOf_getElem hn x (by rw [extEdges_length]; exact hx)
  rw [←getD_lt (0,0) (by rw [extEdges_length]; exact hx),extEdges_getD N x hx,he] at h1
  exact h1

theorem isRimB_iff (d : Nat × Nat) : isRimB d=true ↔ ∃ a, a<6 ∧ d=rimEdge a := by
  unfold isRimB; simp [List.any_eq_true,List.mem_range]

/-- **`hDecode` discharged.** Every mask accepted by `decode` satisfies the decoded-forest
tests used by Lemma 3.7, for the actual incidences, for every `N ≥ 1`. -/
theorem decode_sound (hN : 1≤N) (e : List Bool) (h : decode N e=true) :
    DecodedForest N 1797 2697 (extEnds N) (port N) (portOuter N) e := by
  unfold decode at h
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen,hD1⟩,_⟩,_⟩,_⟩,hU⟩,⟨⟨hu01,hu02⟩,hu12⟩⟩,hL⟩,hR⟩,hA⟩,hcount⟩ := h
  -- notation
  let esU := selEdges N e upperV
  let esL := selEdges N e lowerV
  let esA := selEdges N e allV
  let lu := labels 1797 esU
  let ll := labels 1797 esL
  let la := labels 1797 esA
  obtain ⟨hsU,_⟩ := treeParts_stable hU
  obtain ⟨hsL,_⟩ := treeParts_stable hL
  obtain ⟨hsA,hrA⟩ := treeParts_stable hA
  have hiL : LabInv esL ll := labels_inv 1797 esL
  have hiA : LabInv esA la := labels_inv 1797 esA
  have hpo : ∀ c, c<3 → poFace N c=(I0 (portIdx c)).1 := poFace_eq N hN
  -- the rim map
  let upperRim : Nat → Nat := fun a => (locEnds N (rimIdx N a)).1
  let rimFor : Nat → Nat := fun q =>
    ((List.range 6).find? (fun a => labAt ll (lowerRim N a)==labAt ll q)).getD 0
  let φ : Nat → Nat := fun q => if q<561 then labAt lu q else labAt lu (upperRim (rimFor q))
  have hφpair : ∀ p, p∈esA → φ p.1=φ p.2 := by
    intro p hp
    obtain ⟨x,hx,hb,hnp,hpi,rfl,_,_⟩ := sel_nonport N e allV p hp
    obtain ⟨_,_,hr⟩ := inc_spec x hx
    rcases hr with ⟨h,_⟩|⟨_,h12,h2,_,hrim,hnrim⟩
    · rw [hnp] at h; exact absurd h (by decide)
    cases hri : isRimB (E0 x)
    · rcases hnrim hri with hu|hl
      · have hmem : I0 x∈esU := sel_of N e upperV x hx hb hnp hpi (by simp [upperV]; omega)
          (by simp [upperV]; omega)
        have this : labAt lu (I0 x).1=labAt lu (I0 x).2 := stable_adj hsU _ _ (Or.inl hmem)
        simp only [φ,iteT (show (I0 x).1<561 by omega),iteT hu]; exact this
      · have hmem : I0 x∈esL := sel_of N e lowerV x hx hb hnp hpi (by simp [lowerV]; omega)
          (by simp [lowerV]; omega)
        have this : labAt ll (I0 x).1=labAt ll (I0 x).2 := stable_adj hsL _ _ (Or.inl hmem)
        simp only [φ,iteF (show ¬(I0 x).1<561 by omega),iteF (show ¬(I0 x).2<561 by omega),rimFor]
        rw [this]
    · obtain ⟨h1,h2'⟩ := hrim hri
      obtain ⟨a,ha,hea⟩ := (isRimB_iff _).mp hri
      have hra := rimIdx_of N a x hx hea
      have hup : upperRim a=(I0 x).1 := by simp only [upperRim]; rw [hra,locEnds_nonport N x hx hnp]
      have hlow : lowerRim N a=(I0 x).2 := by unfold lowerRim; rw [hra,locEnds_nonport N x hx hnp]
      -- the rim found for the lower end is `a`
      have hfind : rimFor (I0 x).2=a := by
        simp only [rimFor]
        cases hf : (List.range 6).find? (fun a' => labAt ll (lowerRim N a')==labAt ll (I0 x).2) with
        | none =>
          rw [List.find?_eq_none] at hf
          exact absurd (by rw [hlow]; simp) (hf a (List.mem_range.mpr ha))
        | some a' =>
          have hpa' := List.find?_some hf
          have hma' := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          simp only [beq_iff_eq] at hpa'
          simp only [Option.getD_some]
          -- D6 uniqueness at the root `labAt ll (I0 x).2`
          have hroot : labAt ll (I0 x).2∈roots 1797 lowerV ll := by
            rw [mem_roots]
            have hin := reach_inside (V := lowerV) (fun p hp => by
              obtain ⟨_,_,_,_,_,rfl,h3,h4⟩ := sel_nonport N e lowerV p hp; exact ⟨h3,h4⟩) (hiL (I0 x).2)
            have hlv : lowerV (labAt ll (I0 x).2)=true := by
              rcases hin with h|h
              · rw [←h]; simp [lowerV]; omega
              · exact h
            simp only [lowerV,Bool.and_eq_true,decide_eq_true_eq] at hlv
            exact ⟨hlv.2,by simp [lowerV]; omega,label_idem hiL hsL _⟩
          have h1' := List.all_eq_true.mp hR _ hroot
          simp only [beq_iff_eq] at h1'
          obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp h1'
          have hm1 : a∈(List.range 6).filter (fun a'' => labAt ll (lowerRim N a'')==labAt ll (I0 x).2) := by
            rw [List.mem_filter]; exact ⟨List.mem_range.mpr ha,by rw [hlow]; simp⟩
          have hm2 : a'∈(List.range 6).filter (fun a'' => labAt ll (lowerRim N a'')==labAt ll (I0 x).2) := by
            rw [List.mem_filter]; exact ⟨List.mem_range.mpr hma',by simp [hpa']⟩
          rw [hz] at hm1 hm2
          simp only [List.mem_singleton] at hm1 hm2
          rw [hm1,hm2]
      simp only [φ,iteT (show (I0 x).1<561 by omega),iteF (show ¬(I0 x).2<561 by omega)]
      rw [hfind,hup]
  have hφ : ∀ u v, Adj esA u v → φ u=φ v := by
    intro u v huv
    rcases huv with h|h
    · exact hφpair _ h
    · exact (hφpair _ h).symm
  -- port faces: distinct in the full forest
  have hpoU : ∀ c, c<3 → φ (poFace N c)=labAt lu (poFace N c) := by
    intro c hc; simp only [φ]; rw [iteT (by rw [hpo c hc]; exact port_faces_upper c hc)]
  have hdist : ∀ c d, c<3 → d<3 → c≠d → labAt la (poFace N c)≠labAt la (poFace N d) := by
    intro c d hc hd hcd heq
    have hr := reach_of_label hiA heq
    have := reach_label φ hφ hr
    rw [hpoU c hc,hpoU d hd] at this
    have hc' : c=0 ∨ c=1 ∨ c=2 := by omega
    have hd' : d=0 ∨ d=1 ∨ d=2 := by omega
    rcases hc' with rfl|rfl|rfl <;> rcases hd' with rfl|rfl|rfl
    · exact hcd rfl
    · exact hu01 this
    · exact hu02 this
    · exact hu01 this.symm
    · exact hcd rfl
    · exact hu12 this
    · exact hu02 this.symm
    · exact hu12 this.symm
    · exact hcd rfl
  -- every label of the full forest is the label of a port face
  have hinA : ∀ q, q<1797 → labAt la q∈roots 1797 allV la := by
    intro q hq
    rw [mem_roots]
    have hin := reach_inside (V := allV) (fun p hp => by
      obtain ⟨_,_,_,_,_,rfl,h3,h4⟩ := sel_nonport N e allV p hp; exact ⟨h3,h4⟩) (hiA q)
    have hav : allV (labAt la q)=true := by
      rcases hin with h|h
      · rw [←h]; simp [allV]; exact hq
      · exact h
    simp only [allV,decide_eq_true_eq] at hav
    exact ⟨hav,by simp [allV]; exact hav,label_idem hiA hsA _⟩
  have hpoA : ∀ c, c<3 → poFace N c<1797 := by
    intro c hc; rw [hpo c hc]; have := port_faces_upper c hc; omega
  have hcover : ∀ q, q<1797 → labAt la q=labAt la (poFace N 0) ∨ labAt la q=labAt la (poFace N 1) ∨
      labAt la q=labAt la (poFace N 2) :=
    fun q hq => three_exhaust _ hrA (roots_nodup _ _ _) _ _ _
      (hinA _ (hpoA 0 (by decide))) (hinA _ (hpoA 1 (by decide))) (hinA _ (hpoA 2 (by decide)))
      (hdist 0 1 (by decide) (by decide) (by decide)) (hdist 0 2 (by decide) (by decide) (by decide))
      (hdist 1 2 (by decide) (by decide) (by decide)) _ (hinA q hq)
  -- the component labelling
  let cl : Nat → Nat := fun q =>
    if labAt la q=labAt la (poFace N 0) then 0 else if labAt la q=labAt la (poFace N 1) then 1 else 2
  have hcl : ∀ q, q<1797 → cl q<3 ∧ labAt la q=labAt la (poFace N (cl q)) := by
    intro q hq
    simp only [cl]
    rcases hcover q hq with h|h|h
    · rw [iteT h]; exact ⟨by decide,h⟩
    · by_cases h0 : labAt la q=labAt la (poFace N 0)
      · rw [iteT h0]; exact ⟨by decide,h0⟩
      · rw [iteF h0,iteT h]; exact ⟨by decide,h⟩
    · by_cases h0 : labAt la q=labAt la (poFace N 0)
      · rw [iteT h0]; exact ⟨by decide,h0⟩
      · by_cases h1 : labAt la q=labAt la (poFace N 1)
        · rw [iteF h0,iteT h1]; exact ⟨by decide,h1⟩
        · rw [iteF h0,iteF h1]; exact ⟨by decide,h⟩
  have hclport : ∀ c, c<3 → cl (poFace N c)=c := by
    intro c hc
    simp only [cl]
    have hc' : c=0 ∨ c=1 ∨ c=2 := by omega
    rcases hc' with rfl|rfl|rfl
    · rw [iteT rfl]
    · rw [iteF (hdist 1 0 (by decide) (by decide) (by decide)),iteT rfl]
    · rw [iteF (hdist 2 0 (by decide) (by decide) (by decide)),
        iteF (hdist 2 1 (by decide) (by decide) (by decide))]
  -- reachability transported to global face numbers
  have hlift : ∀ u v, Reach (Adj esA) u v →
      Reach (InnerAdj 2697 (extEnds N) (port N) e) (u+(2*N+1)) (v+(2*N+1)) := by
    intro u v hr
    apply reach_image (fun q => q+(2*N+1)) _ hr
    intro a b hab
    left
    have key : ∀ p, p∈esA → InnerAdj 2697 (extEnds N) (port N) e (p.1+(2*N+1)) (p.2+(2*N+1)) := by
      intro p hp
      obtain ⟨x,hx,hb,hnp,hpi,rfl,_,_⟩ := sel_nonport N e allV p hp
      refine ⟨x,hx,hb,isPortIdx_false N hpi,?_⟩
      rw [extEnds_nonport N x hx hnp]; left; exact ⟨rfl,rfl⟩
    rcases hab with h|h
    · exact key _ h
    · obtain ⟨y,hy,hyb,hyp,hj⟩ := key _ h
      exact ⟨y,hy,hyb,hyp,joins_symm hj⟩
  -- assemble
  refine ⟨hlen,fun c hc => ?_,hcount,fun q => cl (q-(2*N+1)),?_,fun c hc => ?_,fun q h1 h2 => ?_⟩
  · have hr := List.all_eq_true.mp hD1 _ (required_ports c hc)
    unfold bitEdge at hr
    rw [portEdge_shift] at hr
    exact hr
  · intro x hx hb hne
    have hnp := nonport_of_ne N x hx hne
    have hmem : I0 x∈esA := by
      obtain ⟨_,_,hr⟩ := inc_spec x hx
      rcases hr with ⟨h,_⟩|⟨_,_,h2,_⟩
      · rw [hnp] at h; exact absurd h (by decide)
      · exact sel_of N e allV x hx hb hnp (isPortIdx_of_ne N hne) (by simp [allV]; omega)
          (by simp [allV]; omega)
    rw [extEnds_nonport N x hx hnp]
    simp only [Nat.add_sub_cancel]
    have hst : labAt la (I0 x).1=labAt la (I0 x).2 := stable_adj hsA _ _ (Or.inl hmem)
    simp only [cl]
    rw [hst]
  · simp only
    rw [portOuter_eq N hN c hc,Nat.add_sub_cancel,←hpo c hc]
    exact hclport c hc
  · simp only
    obtain ⟨h3,hl⟩ := hcl (q-(2*N+1)) (by omega)
    refine ⟨h3,?_⟩
    rw [portOuter_eq N hN _ h3,←hpo _ h3]
    have hr := reach_of_label hiA hl.symm
    have := hlift _ _ hr
    rwa [show q-(2*N+1)+(2*N+1)=q by omega] at this

end Sound

end ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
