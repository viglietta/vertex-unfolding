module

public import ConvexUnfolding.Nets.Exterior.ExteriorMeshData
public import ConvexUnfolding.Nets.Exterior.ExteriorMeshDataT
public import ConvexUnfolding.Polyhedron.Generator.ReferenceOrderData
public import ConvexUnfolding.Polyhedron.Generator.FixedGuardConstruction
public import ConvexUnfolding.Nets.Fibers.SourcePatchLabels
public import ConvexUnfolding.Nets.Fibers.AllMaskCount

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The exterior mesh, its labels and incidences; `hFrame` and `hLabels`

Concrete Lean definitions, for every number
`N` of sources, of the labelled mesh used by the design notes Section 1.3
and by the Python `ExteriorBlueprint`:

* `extFaces N`: the 1797 source-free faces = the inherited literal
  reference face list `ReferenceOrderData.referenceArray` without its first face
  `(0,1,2)`, relabelled by the inherited `sourceShift N`;
* `srcFaces N`: the source patch, the inherited emission
  `SourceRows.labels 2 285 N`; `fullFaces N = srcFaces N ++ extFaces N`;
* `extEdges N` (Python `exterior_edges`), `srcEdge j` (label `3i+k`),
  `fullLabels N` (Python `Body.edges`: `mergeSort` of all labels in tuple order);
* `incid` (Python `incidence[e]`), `extEnds`, `port`, `portOuter`, and the
  position maps `extPos`, `srcPos`, `posLabel`.

Proved here:

* `frame_incidence`: `FrameIncidence N 1797 2697 (extEnds N) (port N) (portOuter N)`
  for every `N ≥ 1` (discharges `hFrame` of `AllMaskCount.all_mask_count`);
* `label_partition`: `LabelPartition (2697+3N) 2697 (3N) (extPos N) (srcPos N) (posLabel N)`
  for every `N` (discharges `hLabels`);
* `incid0_exact`, `incid_full_nonport`, `incid_full_port`: exact incidences (every
  exterior label lies on exactly two faces);
* `extEdges_spec`, `fullLabels_sorted`, `sorted_unique`: the label lists are the
  strictly sorted lists of the edges (Python `sorted(set(...))`), `upper_spec`.

The fixed `N = 0` facts are checked by kernel evaluation of Boolean checkers on the
literal certificate data of `ExteriorMeshData` (`decide +kernel`, about 25 s of CPU in
total on this machine); the passage to every `N` is by proof (the shift is strictly
monotone and leaves labels below 285 fixed).

-/

@[expose] public section

namespace ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

open ConvexUnfolding.SectionC ConvexUnfolding.SectionG
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionG.ReachTools ConvexUnfolding.SectionG.LabelGluing

set_option maxRecDepth 100000

/-! ### Generic list tools -/

theorem iteT {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b)=a := by
  simp [h]
theorem iteF {α : Sort _} {c : Prop} [Decidable c] (h : ¬c) (a b : α) : (if c then a else b)=b := by
  simp [h]


/-- Blocks of length `k` (the last one shorter); `fuel` bounds the number of blocks. -/
def chunks {α : Type} (k : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | fuel+1, l => match l with
    | [] => []
    | a::t => (a::t).take k :: chunks k fuel ((a::t).drop k)

/-- Two-level lookup in a chunked list. -/
def lk {α : Type} (k : Nat) (c : List (List α)) (d : α) (i : Nat) : α :=
  (c.getD (i/k) []).getD (i%k) d

theorem lk_chunks {α : Type} (k : Nat) (hk : 0<k) (d : α) :
    ∀ (fuel : Nat) (l : List α), l.length ≤ fuel → ∀ i, lk k (chunks k fuel l) d i = l.getD i d
  | 0, l, h, i => by
    have : l=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [chunks,lk]
  | fuel+1, [], _, i => by simp [chunks,lk]
  | fuel+1, a::t, h, i => by
    unfold lk; simp only [chunks]
    by_cases hi : i<k
    · rw [Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi]
      simp [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hi]
    · have hrec := lk_chunks k hk d fuel ((a::t).drop k) (by simp at h ⊢; omega) (i-k)
      unfold lk at hrec
      rw [Nat.div_eq_sub_div hk (by omega),Nat.mod_eq_sub_mod (by omega),List.getD_cons_succ,hrec]
      simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]
      congr 2; omega

/-- Zip check with index. -/
def zipAll {α β : Type} (p : Nat → α → β → Bool) : Nat → List α → List β → Bool
  | k, a::as, b::bs => p k a b && zipAll p (k+1) as bs
  | _, [], [] => true
  | _, _, _ => false

theorem zipAll_spec {α β : Type} (p : Nat → α → β → Bool) (da : α) (db : β) :
    ∀ k (as : List α) (bs : List β), zipAll p k as bs=true →
      as.length=bs.length ∧ ∀ i, i<as.length → p (k+i) (as.getD i da) (bs.getD i db)=true
  | k, a::as, b::bs, h => by
    simp only [zipAll,Bool.and_eq_true] at h
    obtain ⟨h1,h2⟩ := h
    obtain ⟨hl,hr⟩ := zipAll_spec p da db (k+1) as bs h2
    refine ⟨by simp [hl],fun i hi => ?_⟩
    match i with
    | 0 => simpa using h1
    | i+1 =>
      have := hr i (by simp at hi; omega)
      simp only [List.getD_cons_succ]; rw [show k+(i+1)=k+1+i by omega]; exact this
  | _, [], [], _ => ⟨rfl,fun i hi => by simp at hi⟩
  | _, [], _::_, h => by simp [zipAll] at h
  | _, _::_, [], h => by simp [zipAll] at h

/-- Lexicographic strict order on vertex pairs (Python tuple order). -/
def lexLt (a b : Nat × Nat) : Bool := a.1<b.1 || (a.1==b.1 && a.2<b.2)

def strictSorted : List (Nat × Nat) → Bool
  | a::b::t => lexLt a b && strictSorted (b::t)
  | _ => true

theorem lexLt_trans {a b c : Nat × Nat} (h1 : lexLt a b=true) (h2 : lexLt b c=true) :
    lexLt a c=true := by
  unfold lexLt at *
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq] at *
  omega

theorem lexLt_ne {a b : Nat × Nat} (h : lexLt a b=true) : a≠b := by
  intro he; subst he; unfold lexLt at h
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq] at h; omega

theorem strictSorted_pairwise : ∀ l : List (Nat × Nat), strictSorted l=true →
    l.Pairwise (fun a b => lexLt a b=true)
  | [], _ => List.Pairwise.nil
  | [a], _ => by simp
  | a::b::t, h => by
    simp only [strictSorted,Bool.and_eq_true] at h
    have ih := strictSorted_pairwise (b::t) h.2
    refine List.Pairwise.cons (fun x hx => ?_) ih
    rcases List.mem_cons.mp hx with rfl|hx
    · exact h.1
    · exact lexLt_trans h.1 (List.rel_of_pairwise_cons ih hx)

theorem strictSorted_nodup (l : List (Nat × Nat)) (h : strictSorted l=true) : l.Nodup :=
  (strictSorted_pairwise l h).imp (fun h => lexLt_ne h)

/-- Two strictly sorted lists with the same members are equal. -/
theorem sorted_unique : ∀ l m : List (Nat × Nat), l.Pairwise (fun a b => lexLt a b=true) →
    m.Pairwise (fun a b => lexLt a b=true) → (∀ x, x∈l ↔ x∈m) → l=m
  | [], [], _, _, _ => rfl
  | [], b::_, _, _, h => absurd ((h b).mpr (by simp)) (by simp)
  | a::_, [], _, _, h => absurd ((h a).mp (by simp)) (by simp)
  | a::l, b::m, hl, hm, h => by
    have hab : a=b := by
      have ha := (h a).mp (by simp)
      have hb := (h b).mpr (by simp)
      rcases List.mem_cons.mp ha with he|ha'
      · exact he
      rcases List.mem_cons.mp hb with he|hb'
      · exact he.symm
      have h1 := List.rel_of_pairwise_cons hm ha'
      have h2 := List.rel_of_pairwise_cons hl hb'
      exact absurd (lexLt_trans h1 h2) (fun h => lexLt_ne h rfl)
    subst hab
    rw [sorted_unique l m (List.Pairwise.of_cons hl) (List.Pairwise.of_cons hm) (fun x => ?_)]
    constructor
    · intro hx
      have := (h x).mp (by simp [hx])
      rcases List.mem_cons.mp this with he|hm'
      · subst he; exact absurd (List.rel_of_pairwise_cons hl hx) (fun h => lexLt_ne h rfl)
      · exact hm'
    · intro hx
      have := (h x).mpr (by simp [hx])
      rcases List.mem_cons.mp this with he|hl'
      · subst he; exact absurd (List.rel_of_pairwise_cons hm hx) (fun h => lexLt_ne h rfl)
      · exact hl'

/-! ### Faces, edges and incidences -/

abbrev Tri := Nat × Nat × Nat

/-- Python `edge(a,b)`: the increasing pair. -/
def edgeOf (a b : Nat) : Nat × Nat := (min a b,max a b)

/-- The three edges of a face `(a,b,c)`: `ab`, `bc`, `ac`. -/
def faceEdges (f : Tri) : List (Nat × Nat) := [edgeOf f.1 f.2.1,edgeOf f.2.1 f.2.2,edgeOf f.1 f.2.2]

def hasEdge (f : Tri) (e : Nat × Nat) : Bool :=
  e==edgeOf f.1 f.2.1 || e==edgeOf f.2.1 f.2.2 || e==edgeOf f.1 f.2.2

theorem hasEdge_iff (f : Tri) (e : Nat × Nat) : hasEdge f e=true ↔ e∈faceEdges f := by
  unfold hasEdge faceEdges; simp [or_assoc]

/-- Python `incidence[e]`: the indices `k, k+1, ...` of the faces carrying `e`, in order. -/
def incidFrom (e : Nat × Nat) : Nat → List Tri → List Nat
  | _, [] => []
  | k, f::fs => if hasEdge f e then k::incidFrom e (k+1) fs else incidFrom e (k+1) fs

def incid (fs : List Tri) (e : Nat × Nat) : List Nat := incidFrom e 0 fs

theorem incidFrom_append (e : Nat × Nat) : ∀ (k : Nat) (A B : List Tri),
    incidFrom e k (A++B)=incidFrom e k A++incidFrom e (k+A.length) B
  | k, [], B => by simp [incidFrom]
  | k, f::A, B => by
    simp only [List.cons_append,incidFrom]
    rw [incidFrom_append e (k+1) A B,show k+1+A.length=k+(f::A).length by simp; omega]
    split <;> simp

theorem incidFrom_offset (e : Nat × Nat) : ∀ (k : Nat) (A : List Tri),
    incidFrom e k A=(incidFrom e 0 A).map (·+k)
  | k, [] => rfl
  | k, f::A => by
    simp only [incidFrom]
    rw [incidFrom_offset e (k+1) A,incidFrom_offset e 1 A]
    have : (incidFrom e 0 A).map (·+(k+1))=((incidFrom e 0 A).map (·+1)).map (·+k) := by
      rw [List.map_map]; apply List.map_congr_left; intro x _; simp; omega
    split <;> simp [this]

theorem mem_incidFrom (e : Nat × Nat) : ∀ (k : Nat) (A : List Tri) (i : Nat),
    i∈incidFrom e k A ↔ k≤i ∧ i<k+A.length ∧ hasEdge (A.getD (i-k) (0,0,0)) e=true
  | k, [], i => by simp [incidFrom]; omega
  | k, f::A, i => by
    have ih := mem_incidFrom e (k+1) A i
    simp only [incidFrom]
    have hs : ∀ j, (f::A).getD (j+1) (0,0,0)=A.getD j (0,0,0) := fun j => List.getD_cons_succ
    by_cases hik : i=k
    · subst hik
      have : ¬ i∈incidFrom e (i+1) A := fun h => by have := (ih.mp h).1; omega
      split
      · next hf => simp [hf]
      · next hf => simp [this,hf]
    · have hm : i∈(if hasEdge f e=true then k::incidFrom e (k+1) A else incidFrom e (k+1) A) ↔
          i∈incidFrom e (k+1) A := by split <;> simp [hik]
      rw [hm,ih]
      constructor
      · rintro ⟨h1,h2,h3⟩
        refine ⟨by omega,by simp; omega,?_⟩
        rw [show i-k=(i-(k+1))+1 by omega,hs]; exact h3
      · rintro ⟨h1,h2,h3⟩
        refine ⟨by omega,by simp at h2; omega,?_⟩
        rw [show i-k=(i-(k+1))+1 by omega,hs] at h3; exact h3

theorem incidFrom_pairwise (e : Nat × Nat) : ∀ (k : Nat) (A : List Tri),
    (incidFrom e k A).Pairwise (·<·)
  | k, [] => List.Pairwise.nil
  | k, f::A => by
    simp only [incidFrom]
    split
    · refine List.Pairwise.cons (fun x hx => ?_) (incidFrom_pairwise e (k+1) A)
      have := ((mem_incidFrom e (k+1) A x).mp hx).1; omega
    · exact incidFrom_pairwise e (k+1) A

theorem pairwise_lt_single : ∀ (l : List Nat) (a : Nat), l.Pairwise (·<·) →
    (∀ y, y∈l ↔ y=a) → l=[a]
  | [], a, _, h => absurd ((h a).mpr rfl) (by simp)
  | p::t, a, hl, h => by
    have hp : p=a := (h p).mp (by simp)
    subst hp
    cases t with
    | nil => rfl
    | cons q t =>
      have hq : q=p := (h q).mp (by simp)
      have := List.rel_of_pairwise_cons hl (show q∈q::t by simp)
      omega

theorem pairwise_lt_pair : ∀ (l : List Nat) (a b : Nat), a<b → l.Pairwise (·<·) →
    (∀ y, y∈l ↔ y=a ∨ y=b) → l=[a,b]
  | [], a, _, _, _, h => absurd ((h a).mpr (Or.inl rfl)) (by simp)
  | p::t, a, b, hab, hl, h => by
    have hp := (h p).mp (by simp)
    have hbmem := (h b).mpr (Or.inr rfl)
    rcases hp with rfl|rfl
    · have ht : t=[b] := pairwise_lt_single t b (List.Pairwise.of_cons hl) (fun y => by
        constructor
        · intro hy
          have := List.rel_of_pairwise_cons hl hy
          rcases (h y).mp (by simp [hy]) with h1|h1 <;> omega
        · rintro rfl
          rcases List.mem_cons.mp hbmem with h1|h1
          · omega
          · exact h1)
      rw [ht]
    · have ha := (h a).mpr (Or.inl rfl)
      rcases List.mem_cons.mp ha with h1|h1
      · omega
      · have := List.rel_of_pairwise_cons hl h1; omega

/-! ### The fixed exterior mesh at `N = 0` and its kernel-checked facts -/

/-- The 1797 source-free faces of the reference, at `N = 0`: the literal reference face list without its first face `(0,1,2)` (which the source patch replaces). -/
def extFaces0 : List Tri := ReferenceOrderData.referenceArray.toList.drop 1


def isPortB (e : Nat × Nat) : Bool := e==(0,1) || e==(1,2) || e==(0,2)

/-- The six rim hinges `(3+a, 3+(a+1 mod 6))`, as increasing pairs. -/
def rimEdge (a : Nat) : Nat × Nat := edgeOf (3+a) (3+(a+1)%6)

def isRimB (e : Nat × Nat) : Bool := (List.range 6).any (fun a => e==rimEdge a)

/-- Upper source-free faces are the first 561 (checked against vertex labels below). -/
def upperQ (q : Nat) : Bool := q<561

abbrev CE : List (List (Nat × Nat)) := CELit
abbrev CF : List (List Tri) := CFLit
abbrev CI : List (List (Nat × Nat)) := CILit

/-- Incidence certificate test for edge `e` with certificate `q`. -/
def incOK (_ : Nat) (e : Nat × Nat) (q : Nat × Nat) : Bool :=
  decide (q.1<1797) && hasEdge (lk 64 CF (0,0,0) q.1) e &&
  ((isPortB e && q.2==q.1) ||
   (!isPortB e && decide (q.1<q.2) && decide (q.2<1797) && hasEdge (lk 64 CF (0,0,0) q.2) e &&
     (!isRimB e || (decide (q.1<561) && decide (561≤q.2))) &&
     (isRimB e || decide (q.2<561) || decide (561≤q.1))))

def hit (q : Nat) (p : Nat × Nat) : Bool := p.1==q || p.2==q

/-- Face certificate test for face `f` at position `q` with edge positions `t`. -/
def faceOK (q : Nat) (f : Tri) (t : Nat × Nat × Nat) : Bool :=
  decide (t.1<2697) && decide (t.2.1<2697) && decide (t.2.2<2697) &&
  lk 64 CE (0,0) t.1==edgeOf f.1 f.2.1 && lk 64 CE (0,0) t.2.1==edgeOf f.2.1 f.2.2 &&
  lk 64 CE (0,0) t.2.2==edgeOf f.1 f.2.2 &&
  hit q (lk 64 CI (0,0) t.1) && hit q (lk 64 CI (0,0) t.2.1) && hit q (lk 64 CI (0,0) t.2.2)

def upperOK (q : Nat) (f : Tri) (_ : Unit) : Bool :=
  upperQ q==(decide (f.1<285) && decide (f.2.1<285) && decide (f.2.2<285))

theorem lengths_ok : extEdgesLit.length=2697 ∧ incLit.length=2697 ∧ extFaces0.length=1797 ∧
    faceIdxLit.length=1797 := by decide +kernel

theorem chunks_ok : chunks 64 2697 extEdgesLit=CELit ∧ chunks 64 2697 incLit=CILit ∧
    chunks 64 1797 extFaces0=CFLit := by decide +kernel

theorem sorted_ok : strictSorted extEdgesLit=true := by decide +kernel

theorem inc_ok : zipAll incOK 0 extEdgesLit incLit=true := by decide +kernel

theorem face_ok : zipAll faceOK 0 extFaces0 faceIdxLit=true := by decide +kernel

theorem upper_ok : zipAll upperOK 0 extFaces0 (List.replicate 1797 ())=true := by decide +kernel

theorem ports_ok : extEdgesLit.idxOf (0,1)=0 ∧ extEdgesLit.idxOf (1,2)=13 ∧
    extEdgesLit.idxOf (0,2)=1 := by decide +kernel

theorem reference_head : ReferenceOrderData.referenceArray.toList.head? = some (0,1,2) := by
  decide +kernel

/-! ### Statements extracted from the kernel checks -/

theorem getD_lt {α : Type} {l : List α} {i : Nat} (d : α) (h : i<l.length) : l.getD i d=l[i] := by
  simp [List.getD_eq_getElem?_getD,h]

/-- The `x`-th exterior edge and its certificate, at `N = 0`. -/
def E0 (x : Nat) : Nat × Nat := FastTable.get (0,0) extEdgesLitT x
def I0 (x : Nat) : Nat × Nat := FastTable.get (0,0) incLitT x

theorem E0_eq (x : Nat) : E0 x = extEdgesLit.getD x (0,0) := by
  unfold E0; rw [extEdgesLitT_eq, FastTable.get_ofList]
theorem I0_eq (x : Nat) : I0 x = incLit.getD x (0,0) := by
  unfold I0; rw [incLitT_eq, FastTable.get_ofList]
def F0 (q : Nat) : Tri := extFaces0.getD q (0,0,0)

theorem lkE (i : Nat) : lk 64 CE (0,0) i=E0 i := by
  rw [show CE=chunks 64 2697 extEdgesLit from chunks_ok.1.symm, E0_eq]
  exact lk_chunks 64 (by decide) _ 2697 _ (Nat.le_of_eq lengths_ok.1) i
theorem lkI (i : Nat) : lk 64 CI (0,0) i=I0 i := by
  rw [show CI=chunks 64 2697 incLit from chunks_ok.2.1.symm, I0_eq]
  exact lk_chunks 64 (by decide) _ 2697 _ (Nat.le_of_eq lengths_ok.2.1) i
theorem lkF (i : Nat) : lk 64 CF (0,0,0) i=F0 i := by
  rw [show CF=chunks 64 1797 extFaces0 from chunks_ok.2.2.symm]
  exact lk_chunks 64 (by decide) _ 1797 _ (Nat.le_of_eq lengths_ok.2.2.1) i

theorem extEdgesLit_nodup : extEdgesLit.Nodup := strictSorted_nodup _ sorted_ok

theorem E0_inj {x y : Nat} (hx : x<2697) (hy : y<2697) (h : E0 x=E0 y) : x=y := by
  have hl := lengths_ok.1
  have h1 := List.Nodup.idxOf_getElem extEdgesLit_nodup x (by omega)
  have h2 := List.Nodup.idxOf_getElem extEdgesLit_nodup y (by omega)
  rw [E0_eq, E0_eq] at h
  rw [getD_lt _ (by omega),getD_lt _ (by omega)] at h
  rw [←h1,←h2,h]

theorem incOK_spec (k : Nat) (e q : Nat × Nat) (h : incOK k e q=true) :
    q.1<1797 ∧ hasEdge (F0 q.1) e=true ∧
    ((isPortB e=true ∧ q.2=q.1) ∨
     (isPortB e=false ∧ q.1<q.2 ∧ q.2<1797 ∧ hasEdge (F0 q.2) e=true ∧
      (isRimB e=true → q.1<561 ∧ 561≤q.2) ∧ (isRimB e=false → q.2<561 ∨ 561≤q.1))) := by
  unfold incOK at h
  rw [lkF,lkF] at h
  cases hp : isPortB e <;> cases hr : isRimB e <;> rw [hp,hr] at h <;>
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_true,
      Bool.not_false,Bool.false_and,Bool.true_and,Bool.and_true,Bool.false_or,Bool.or_false,
      Bool.true_or] at h
  · obtain ⟨⟨h1,h2⟩,⟨⟨h3,h4⟩,h5⟩,h6⟩ := h
    exact ⟨h1,h2,Or.inr ⟨rfl,h3,h4,h5,fun h => absurd h (by decide),fun _ => h6⟩⟩
  · obtain ⟨⟨h1,h2⟩,⟨⟨h3,h4⟩,h5⟩,h6⟩ := h
    exact ⟨h1,h2,Or.inr ⟨rfl,h3,h4,h5,fun _ => h6,fun h => absurd h (by decide)⟩⟩
  · obtain ⟨⟨h1,h2⟩,h3⟩ := h; exact ⟨h1,h2,Or.inl ⟨rfl,h3⟩⟩
  · obtain ⟨⟨h1,h2⟩,h3⟩ := h; exact ⟨h1,h2,Or.inl ⟨rfl,h3⟩⟩

/-- Incidence certificate, as a statement. -/
theorem inc_spec (x : Nat) (hx : x<2697) :
    (I0 x).1<1797 ∧ hasEdge (F0 (I0 x).1) (E0 x)=true ∧
    ((isPortB (E0 x)=true ∧ (I0 x).2=(I0 x).1) ∨
     (isPortB (E0 x)=false ∧ (I0 x).1<(I0 x).2 ∧ (I0 x).2<1797 ∧ hasEdge (F0 (I0 x).2) (E0 x)=true ∧
      (isRimB (E0 x)=true → (I0 x).1<561 ∧ 561≤(I0 x).2) ∧
      (isRimB (E0 x)=false → (I0 x).2<561 ∨ 561≤(I0 x).1))) :=
  E0_eq x ▸ I0_eq x ▸
    incOK_spec _ _ _ ((zipAll_spec incOK (0,0) (0,0) 0 _ _ inc_ok).2 x (by rw [lengths_ok.1]; exact hx))

/-- Face certificate, as a statement. -/
theorem face_spec (q : Nat) (hq : q<1797) :
    ∀ e, hasEdge (F0 q) e=true → ∃ x, x<2697 ∧ E0 x=e ∧ ((I0 x).1=q ∨ (I0 x).2=q) := by
  have h := (zipAll_spec faceOK (0,0,0) (0,0,0) 0 _ _ face_ok).2 q (by rw [lengths_ok.2.2.1]; exact hq)
  simp only [Nat.zero_add,faceOK,lkE,lkI,hit] at h
  intro e he
  revert h
  generalize faceIdxLit.getD q (0,0,0)=t
  intro h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩ := h
  unfold hasEdge at he
  simp only [Bool.or_eq_true,beq_iff_eq] at he
  rcases he with (rfl|rfl)|rfl
  · exact ⟨_,h1,h4,h7⟩
  · exact ⟨_,h2,h5,h8⟩
  · exact ⟨_,h3,h6,h9⟩

theorem mem_incid0 (e : Nat × Nat) (y : Nat) :
    y∈incid extFaces0 e ↔ y<1797 ∧ hasEdge (F0 y) e=true := by
  unfold incid F0; rw [mem_incidFrom,lengths_ok.2.2.1]; simp

/-- Exact incidences of every exterior edge in the source-free mesh at `N = 0`:
two faces, or one for the ports. -/
theorem incid0_exact (x : Nat) (hx : x<2697) :
    incid extFaces0 (E0 x)=if isPortB (E0 x) then [(I0 x).1] else [(I0 x).1,(I0 x).2] := by
  obtain ⟨hq1,he1,hrest⟩ := inc_spec x hx
  have hmem : ∀ y, y∈incid extFaces0 (E0 x) ↔ y=(I0 x).1 ∨ y=(I0 x).2 := by
    intro y; rw [mem_incid0]
    constructor
    · rintro ⟨hy,he⟩
      obtain ⟨x',hx',hex,hh⟩ := face_spec y hy (E0 x) he
      have := E0_inj hx' hx hex; subst this
      rcases hh with h|h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · rintro (rfl|rfl)
      · exact ⟨hq1,he1⟩
      · rcases hrest with ⟨_,h2⟩|⟨_,_,h3,h4,_⟩
        · rw [h2]; exact ⟨hq1,he1⟩
        · exact ⟨h3,h4⟩
  have hp := incidFrom_pairwise (E0 x) 0 extFaces0
  rcases hrest with ⟨hp1,h2⟩|⟨hp1,h12,_⟩
  · simp only [hp1,ite_true]
    exact pairwise_lt_single _ _ hp (fun y => by rw [hmem,h2]; simp)
  · simp only [hp1,Bool.false_eq_true,ite_false]
    exact pairwise_lt_pair _ _ _ h12 hp hmem

/-! ### The mesh for `N` sources -/

/-- Python `sourceShift`: inserting `N` sources shifts every lower label by `N`. -/
abbrev sh (N : Nat) : Nat → Nat := FixedGuardConstruction.sourceShift N

def shiftPair (N : Nat) (e : Nat × Nat) : Nat × Nat := (sh N e.1,sh N e.2)

/-- The 1797 source-free faces of the mesh with `N` sources. -/
def extFaces (N : Nat) : List Tri := extFaces0.map (HistoryPlan.mapLabels (sh N))

/-- The `2N+1` source faces, as emitted by the constructor. -/
def srcFaces (N : Nat) : List Tri := SectionD.SourceRows.labels 2 285 N

/-- All faces: the source patch (faces `0..2N`) followed by the source-free faces. -/
def fullFaces (N : Nat) : List Tri := srcFaces N++extFaces N

/-- The exterior edge labels, in sorted order (Python `exterior_edges`). -/
def extEdges (N : Nat) : List (Nat × Nat) := extEdgesLit.map (shiftPair N)

theorem sh_mono {N a b : Nat} : sh N a≤sh N b ↔ a≤b := by
  simp only [sh,FixedGuardConstruction.sourceShift]; split <;> split <;> omega

theorem sh_eq {N a b : Nat} : sh N a=sh N b ↔ a=b :=
  ⟨fun h => FixedGuardConstruction.sourceShift_injective N h,fun h => h ▸ rfl⟩

theorem edgeOf_shift (N a b : Nat) : edgeOf (sh N a) (sh N b)=shiftPair N (edgeOf a b) := by
  unfold edgeOf shiftPair
  have := @sh_mono N a b
  have := @sh_mono N b a
  simp only [Nat.min_def,Nat.max_def]
  split <;> split <;> simp_all <;> omega

theorem shiftPair_eq {N : Nat} {e d : Nat × Nat} : shiftPair N e=shiftPair N d ↔ e=d := by
  unfold shiftPair; constructor
  · intro h; simp only [Prod.mk.injEq,sh_eq] at h; exact Prod.ext h.1 h.2
  · rintro rfl; rfl

theorem hasEdge_shift (N : Nat) (f : Tri) (e : Nat × Nat) :
    hasEdge (HistoryPlan.mapLabels (sh N) f) (shiftPair N e)=hasEdge f e := by
  unfold hasEdge HistoryPlan.mapLabels
  simp only [edgeOf_shift]
  have h : ∀ d, (shiftPair N e==shiftPair N d)=(e==d) := by
    intro d; cases h : (e==d) <;> simp_all [shiftPair_eq]
  simp only [h]

theorem incidFrom_shift (N : Nat) (e : Nat × Nat) : ∀ (k : Nat) (fs : List Tri),
    incidFrom (shiftPair N e) k (fs.map (HistoryPlan.mapLabels (sh N)))=incidFrom e k fs
  | _, [] => rfl
  | k, f::fs => by
    simp only [List.map_cons,incidFrom,hasEdge_shift,incidFrom_shift N e (k+1) fs]

theorem sh_small {N v : Nat} (h : v<285) : sh N v=v := by
  simp [sh,FixedGuardConstruction.sourceShift,h]

theorem shift_not_source (N : Nat) (e : Nat × Nat) :
    ¬(285≤(shiftPair N e).2 ∧ (shiftPair N e).2<285+N) := by
  simp only [shiftPair,sh,FixedGuardConstruction.sourceShift]; split <;> omega

theorem sh_eq_small {N x v : Nat} (hv : v<285) : sh N x=v ↔ x=v := by
  simp only [sh,FixedGuardConstruction.sourceShift]; split <;> omega

theorem isPortB_iff (e : Nat × Nat) : isPortB e=true ↔ e=(0,1) ∨ e=(1,2) ∨ e=(0,2) := by
  unfold isPortB; simp [or_assoc]

theorem isPortB_shift (N : Nat) (e : Nat × Nat) : isPortB (shiftPair N e)=isPortB e := by
  apply Bool.eq_iff_iff.mpr
  rw [isPortB_iff,isPortB_iff]
  rcases e with ⟨a,b⟩
  simp only [shiftPair,Prod.mk.injEq,sh_eq_small (show 0<285 by decide),
    sh_eq_small (show 1<285 by decide),sh_eq_small (show 2<285 by decide)]

/-! ### Source faces -/

open SourcePatchLabels in
theorem srcFaces_getD (N f : Nat) (hf : f≤2*N) : (srcFaces N).getD f (0,0,0)=gen 2 285 N f := by
  rw [srcFaces,labels_gen,getD_lt _ (by simp; omega),List.getElem_ofFn]

theorem srcFaces_length (N : Nat) : (srcFaces N).length=2*N+1 :=
  SectionD.SourceRows.labels_length 2 285 N

/-- An edge of a face with distinct corners joins two distinct corners. -/
theorem hasEdge_corner (t : Tri) (e : Nat × Nat) (h : hasEdge t e=true)
    (h1 : t.1≠t.2.1) (h2 : t.2.1≠t.2.2) (h3 : t.1≠t.2.2) :
    e.1<e.2 ∧ SourcePatchLabels.Corner e.1 t ∧ SourcePatchLabels.Corner e.2 t := by
  rcases t with ⟨x,y,z⟩
  unfold hasEdge at h
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  unfold SourcePatchLabels.Corner
  simp only at h1 h2 h3 ⊢
  rcases h with (rfl|rfl)|rfl <;> simp only [edgeOf,Nat.min_def,Nat.max_def] <;>
    (split <;> omega)

/-- An increasing pair of corners is an edge. -/
theorem hasEdge_of_corner (t : Tri) (a b : Nat) (hab : a<b)
    (ha : SourcePatchLabels.Corner a t) (hb : SourcePatchLabels.Corner b t) : hasEdge t (a,b)=true := by
  rcases t with ⟨x,y,z⟩
  unfold SourcePatchLabels.Corner at ha hb
  simp only at ha hb
  unfold hasEdge edgeOf
  simp only [Bool.or_eq_true,beq_iff_eq,Prod.mk.injEq,Nat.min_def,Nat.max_def]
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    first | omega | (simp only [show ¬ b≤a by omega,show a≤b by omega,ite_true,ite_false]; simp)

open SourcePatchLabels in
theorem gen_distinct (N f : Nat) (_ : f≤2*N) :
    (gen 2 285 N f).1≠(gen 2 285 N f).2.1 ∧ (gen 2 285 N f).2.1≠(gen 2 285 N f).2.2 ∧
    (gen 2 285 N f).1≠(gen 2 285 N f).2.2 := by
  unfold gen; repeat' split
  all_goals simp only; omega

/-- Every edge of a source face is a port or has a source endpoint. -/
theorem src_edge_shape (N f : Nat) (hf : f≤2*N) (e : Nat × Nat)
    (h : hasEdge (SourcePatchLabels.gen 2 285 N f) e=true) :
    isPortB e=true ∨ (285≤e.2 ∧ e.2<285+N) := by
  obtain ⟨d1,d2,d3⟩ := gen_distinct N f hf
  obtain ⟨hlt,ha,hb⟩ := hasEdge_corner _ e h d1 d2 d3
  rw [isPortB_iff]
  rcases e with ⟨a,b⟩
  simp only at hlt ha hb ⊢
  revert ha hb
  unfold SourcePatchLabels.gen SourcePatchLabels.Corner
  repeat' split
  all_goals simp only [Prod.mk.injEq]; omega

def portEdge (c : Nat) : Nat × Nat := if c=0 then (0,1) else if c=1 then (1,2) else (0,2)

/-- The ports lie on exactly one source face each (`N ≥ 1`). -/
theorem src_port (N c f : Nat) (hN : 1≤N) (hc : c<3) (hf : f≤2*N) :
    hasEdge (SourcePatchLabels.gen 2 285 N f) (portEdge c)=true ↔ f=portFace N c := by
  obtain ⟨d1,d2,d3⟩ := gen_distinct N f hf
  have key : ∀ a b, a<b → portEdge c=(a,b) →
      (hasEdge (SourcePatchLabels.gen 2 285 N f) (a,b)=true ↔
        SourcePatchLabels.Corner a (SourcePatchLabels.gen 2 285 N f) ∧
        SourcePatchLabels.Corner b (SourcePatchLabels.gen 2 285 N f)) := by
    intro a b hab _
    constructor
    · intro h; exact (hasEdge_corner _ _ h d1 d2 d3).2
    · rintro ⟨ha,hb⟩; exact hasEdge_of_corner _ a b hab ha hb
  have hc' : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases hc' with rfl|rfl|rfl
  · rw [show portEdge 0=(0,1) from rfl,key 0 1 (by decide) rfl]
    unfold SourcePatchLabels.gen SourcePatchLabels.Corner portFace
    repeat' split
    all_goals (try simp) <;> omega
  · rw [show portEdge 1=(1,2) from rfl,key 1 2 (by decide) rfl]
    unfold SourcePatchLabels.gen SourcePatchLabels.Corner portFace
    repeat' split
    all_goals (try simp) <;> omega
  · rw [show portEdge 2=(0,2) from rfl,key 0 2 (by decide) rfl]
    unfold SourcePatchLabels.gen SourcePatchLabels.Corner portFace
    repeat' split
    all_goals (try simp) <;> omega

theorem mem_incid_src (N : Nat) (e : Nat × Nat) (y : Nat) :
    y∈incid (srcFaces N) e ↔ y≤2*N ∧ hasEdge (SourcePatchLabels.gen 2 285 N y) e=true := by
  unfold incid; rw [mem_incidFrom,srcFaces_length]
  constructor
  · rintro ⟨_,h2,h3⟩; refine ⟨by omega,?_⟩; rwa [Nat.sub_zero,srcFaces_getD N y (by omega)] at h3
  · rintro ⟨h1,h2⟩; refine ⟨by omega,by omega,?_⟩; rwa [Nat.sub_zero,srcFaces_getD N y h1]

/-! ### Incidences in the full mesh -/

theorem incid_full (N : Nat) (e : Nat × Nat) :
    incid (fullFaces N) (shiftPair N e)=
      incid (srcFaces N) (shiftPair N e)++(incid extFaces0 e).map (·+(2*N+1)) := by
  unfold incid fullFaces extFaces
  rw [incidFrom_append,srcFaces_length,Nat.zero_add,incidFrom_shift,
    incidFrom_offset e (2*N+1) extFaces0]

theorem extEdges_getD (N x : Nat) (hx : x<2697) : (extEdges N).getD x (0,0)=shiftPair N (E0 x) := by
  have hl := lengths_ok.1
  rw [E0_eq]
  rw [extEdges,getD_lt _ (by simp; omega),getD_lt _ (by omega),List.getElem_map]

theorem incid_full_nonport (N x : Nat) (hx : x<2697) (hp : isPortB (E0 x)=false) :
    incid (fullFaces N) ((extEdges N).getD x (0,0))=[(I0 x).1+(2*N+1),(I0 x).2+(2*N+1)] := by
  rw [extEdges_getD N x hx,incid_full,incid0_exact x hx]
  simp only [hp,Bool.false_eq_true,ite_false]
  have : incid (srcFaces N) (shiftPair N (E0 x))=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨hy,he⟩ := (mem_incid_src N _ y).mp hy
    rcases src_edge_shape N y hy _ he with h|h
    · rw [isPortB_shift,hp] at h; exact Bool.false_ne_true h
    · exact shift_not_source N _ h
  rw [this]; rfl

theorem portEdge_shift (N c : Nat) : shiftPair N (portEdge c)=portEdge c := by
  unfold portEdge shiftPair; split <;> (try split) <;> simp [sh_small]

/-- Position of port `c` among the exterior labels. -/
def portIdx (c : Nat) : Nat := if c=0 then 0 else if c=1 then 13 else 1

theorem E0_port (c : Nat) (hc : c<3) : E0 (portIdx c)=portEdge c ∧ portIdx c<2697 := by
  have hl := lengths_ok.1
  obtain ⟨h0,h1,h2⟩ := ports_ok
  have hm : ∀ a, extEdgesLit.idxOf a<2697 → E0 (extEdgesLit.idxOf a)=a := by
    intro a ha
    rw [E0_eq]; rw [getD_lt _ (by omega)]; exact List.getElem_idxOf (by omega)
  have hc' : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases hc' with rfl|rfl|rfl
  · have := hm (0,1) (by rw [h0]; decide); rw [h0] at this; exact ⟨this,by decide⟩
  · have := hm (1,2) (by rw [h1]; decide); rw [h1] at this; exact ⟨this,by decide⟩
  · have := hm (0,2) (by rw [h2]; decide); rw [h2] at this; exact ⟨this,by decide⟩

theorem incid_full_port (N c : Nat) (hN : 1≤N) (hc : c<3) :
    incid (fullFaces N) (portEdge c)=[portFace N c,(I0 (portIdx c)).1+(2*N+1)] := by
  obtain ⟨he,hlt⟩ := E0_port c hc
  have hp : isPortB (E0 (portIdx c))=true := by
    rw [he]; unfold portEdge; split <;> (try split) <;> rfl
  have hfull := incid_full N (portEdge c)
  rw [portEdge_shift,←he,incid0_exact _ hlt] at hfull
  simp only [hp,ite_true] at hfull
  rw [←he,hfull]
  have : incid (srcFaces N) (E0 (portIdx c))=[portFace N c] := by
    have hpw : (incid (srcFaces N) (E0 (portIdx c))).Pairwise (·<·) := incidFrom_pairwise _ 0 _
    apply pairwise_lt_single _ _ hpw
    intro y; rw [mem_incid_src,he]
    constructor
    · rintro ⟨h1,h2⟩; exact (src_port N c y hN hc h1).mp h2
    · rintro rfl
      have : portFace N c≤2*N := by unfold portFace; split <;> (try split) <;> omega
      exact ⟨this,(src_port N c _ hN hc this).mpr rfl⟩
  rw [this]; rfl

/-! ### Layout data: incidences and ports (Python `incidence`, `source_ports`) -/

/-- Faces of exterior label `x`: the first two entries of its incidence list in the full mesh. -/
def extEnds (N x : Nat) : Nat × Nat :=
  ((incid (fullFaces N) ((extEdges N).getD x (0,0))).getD 0 0,
   (incid (fullFaces N) ((extEdges N).getD x (0,0))).getD 1 0)

/-- Python `edge_index` of the port `(0,1)`, `(1,2)`, `(0,2)`. -/
def port (N c : Nat) : Nat := (extEdges N).idxOf (portEdge c)

/-- The source-free face at port `c`. -/
def portOuter (N c : Nat) : Nat := (extEnds N (port N c)).2

theorem extEdges_length (N : Nat) : (extEdges N).length=2697 := by
  simp [extEdges,lengths_ok.1]

theorem extEdges_nodup (N : Nat) : (extEdges N).Nodup := by
  unfold extEdges
  exact List.pairwise_map.mpr (extEdgesLit_nodup.imp (fun h he => h (shiftPair_eq.mp he)))

theorem port_eq (N c : Nat) (hc : c<3) : port N c=portIdx c := by
  obtain ⟨he,hlt⟩ := E0_port c hc
  have hn := extEdges_nodup N
  have h1 := List.Nodup.idxOf_getElem hn (portIdx c) (by rw [extEdges_length]; exact hlt)
  rw [←getD_lt (0,0) (by rw [extEdges_length]; exact hlt),extEdges_getD N _ hlt,he,portEdge_shift] at h1
  exact h1

theorem extEnds_nonport (N x : Nat) (hx : x<2697) (hp : isPortB (E0 x)=false) :
    extEnds N x=((I0 x).1+(2*N+1),(I0 x).2+(2*N+1)) := by
  unfold extEnds; rw [incid_full_nonport N x hx hp]; rfl

theorem extEnds_port (N c : Nat) (hN : 1≤N) (hc : c<3) :
    extEnds N (port N c)=(portFace N c,(I0 (portIdx c)).1+(2*N+1)) := by
  obtain ⟨he,hlt⟩ := E0_port c hc
  unfold extEnds
  rw [port_eq N c hc,extEdges_getD N _ hlt,he,portEdge_shift,incid_full_port N c hN hc]; rfl

theorem nonport_of_ne (N x : Nat) (hx : x<2697) (hne : ∀ c, c<3 → x≠port N c) :
    isPortB (E0 x)=false := by
  cases hp : isPortB (E0 x)
  · rfl
  · exfalso
    have hc : ∃ c, c<3 ∧ E0 x=portEdge c := by
      unfold isPortB at hp; simp only [Bool.or_eq_true,beq_iff_eq] at hp
      rcases hp with (h|h)|h
      · exact ⟨0,by decide,by rw [h]; rfl⟩
      · exact ⟨1,by decide,by rw [h]; rfl⟩
      · exact ⟨2,by decide,by rw [h]; rfl⟩
    obtain ⟨c,hc,he⟩ := hc
    obtain ⟨he',hlt⟩ := E0_port c hc
    exact hne c hc (by rw [port_eq N c hc]; exact E0_inj hx hlt (he.trans he'.symm))

/-- **`hFrame` discharged.** The constructor incidences of the actual mesh satisfy
`FrameIncidence` for every `N ≥ 1`, with `nQ = 1797`, `nX = 2697`. -/
theorem frame_incidence (N : Nat) (hN : 1≤N) :
    FrameIncidence N 1797 2697 (extEnds N) (port N) (portOuter N) := by
  refine ⟨fun c hc => ?_,fun x hx hne => ?_⟩
  · obtain ⟨_,hlt⟩ := E0_port c hc
    have hq := (inc_spec _ hlt).1
    refine ⟨by rw [port_eq N c hc]; exact hlt,?_,?_,?_⟩
    · unfold portOuter; rw [extEnds_port N c hN hc]; left; exact ⟨rfl,rfl⟩
    · unfold portOuter; rw [extEnds_port N c hN hc]; simp
    · unfold portOuter; rw [extEnds_port N c hN hc]; simp; omega
  · have hp := nonport_of_ne N x hx hne
    obtain ⟨h1,_,hr⟩ := inc_spec x hx
    rcases hr with ⟨h,_⟩|⟨_,h12,h2,_⟩
    · simp [hp] at h
    · rw [extEnds_nonport N x hx hp]; simp; omega

/-! ### The sorted label list (Python `Body.edges`) and Lemma 3.4's partition -/

/-- Source-internal label `j = 3i+k` (order of `ConvexUnfolding.Nets.Fibers.SourcePatchDual`): the rung
`A_{i-1}A_i` (`X2A_0` for `i = 0`), the spokes `X0A_i`, `X1A_i`; sources `A_i = 285+i`. -/
def srcEdge (j : Nat) : Nat × Nat :=
  (SourcePatchLabels.act (SourcePatchCuts.primEnds (j/3) (j%3)).1,
   SourcePatchLabels.act (SourcePatchCuts.primEnds (j/3) (j%3)).2)

def srcEdges (N : Nat) : List (Nat × Nat) := (List.range (3*N)).map srcEdge

/-- Python's tuple order as a Boolean `≤`. -/
def lexLe (a b : Nat × Nat) : Bool := a.1<b.1 || (a.1==b.1 && a.2≤b.2)

/-- All `2697 + 3N` genuine edge labels in sorted order. -/
def fullLabels (N : Nat) : List (Nat × Nat) := (extEdges N++srcEdges N).mergeSort lexLe

/-- Inverse of `srcEdge` on the `3N` source-internal labels. -/
def srcIdx (N : Nat) (e : Nat × Nat) : Option Nat :=
  if 285≤e.2 ∧ e.2<285+N then
    if e.1=0 then some (3*(e.2-285)+1)
    else if e.1=1 then some (3*(e.2-285)+2)
    else if e=srcEdge (3*(e.2-285)) then some (3*(e.2-285)) else none
  else none
theorem srcEdge_explicit (j : Nat) :
    srcEdge j=if j%3=0 then (if j/3=0 then 2 else 284+j/3,285+j/3)
      else if j%3=1 then (0,285+j/3) else (1,285+j/3) := by
  unfold srcEdge SourcePatchCuts.primEnds SourcePatchLabels.act
  by_cases h0 : j%3=0
  · rw [iteT h0,iteT h0]
    by_cases h1 : j/3=0
    · rw [iteT h1]; simp only [Prod.mk.injEq]; constructor <;> (split <;> omega)
    · rw [iteF h1]; simp only [Prod.mk.injEq]; constructor <;> (split <;> omega)
  · rw [iteF h0,iteF h0]
    by_cases h1 : j%3=1
    · rw [iteT h1,iteT h1]; simp only [Prod.mk.injEq]; constructor <;> (split <;> omega)
    · rw [iteF h1,iteF h1]; simp only [Prod.mk.injEq]; constructor <;> (split <;> omega)
theorem srcIdx_spec (N : Nat) (e : Nat × Nat) (j : Nat) :
    srcIdx N e=some j ↔ j<3*N ∧ srcEdge j=e := by
  rcases e with ⟨a,b⟩
  unfold srcIdx
  simp only
  constructor
  · intro h
    by_cases hb : 285≤b ∧ b<285+N
    · rw [iteT hb] at h
      by_cases ha0 : a=0
      · rw [iteT ha0] at h; cases h; subst ha0
        refine ⟨by omega,?_⟩
        rw [srcEdge_explicit,iteF (by omega),iteT (by omega)]; simp only [Prod.mk.injEq,true_and]; omega
      · rw [iteF ha0] at h
        by_cases ha1 : a=1
        · rw [iteT ha1] at h; cases h; subst ha1
          refine ⟨by omega,?_⟩
          rw [srcEdge_explicit,iteF (by omega),iteF (by omega)]; simp only [Prod.mk.injEq,true_and]; omega
        · rw [iteF ha1] at h
          by_cases he : (a,b)=srcEdge (3*(b-285))
          · rw [iteT he] at h; cases h; exact ⟨by omega,he.symm⟩
          · rw [iteF he] at h; cases h
    · rw [iteF hb] at h; cases h
  · rintro ⟨hj,he⟩
    rw [srcEdge_explicit] at he
    have hb : b=285+j/3 := by
      by_cases h0 : j%3=0
      · rw [iteT h0] at he; simp only [Prod.mk.injEq] at he; omega
      · rw [iteF h0] at he
        by_cases h1 : j%3=1
        · rw [iteT h1] at he; simp only [Prod.mk.injEq] at he; omega
        · rw [iteF h1] at he; simp only [Prod.mk.injEq] at he; omega
    rw [iteT (by omega)]
    have hj3 : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
    rcases hj3 with h3|h3|h3
    · rw [iteT h3] at he
      have ha : a≠0 ∧ a≠1 := by
        by_cases h1 : j/3=0
        · rw [iteT h1] at he; simp only [Prod.mk.injEq] at he; omega
        · rw [iteF h1] at he; simp only [Prod.mk.injEq] at he; omega
      rw [iteF ha.1,iteF ha.2,iteT ?_]
      · congr 1; omega
      · rw [srcEdge_explicit,iteT (by omega),←he]
        simp only [Prod.mk.injEq]
        constructor
        · split <;> split <;> omega
        · omega
    · rw [iteF (by omega),iteT h3] at he
      simp only [Prod.mk.injEq] at he
      rw [iteT he.1.symm]; congr 1; omega
    · rw [iteF (by omega),iteF (by omega)] at he
      simp only [Prod.mk.injEq] at he
      rw [iteF (by omega),iteT he.1.symm]; congr 1; omega

/-- Position of the sorted label `p` (Python: its role as exterior edge `x` or source label `j`). -/
def posLabel (N p : Nat) : Sum Nat Nat :=
  match srcIdx N ((fullLabels N).getD p (0,0)) with
  | some j => .inr j
  | none => .inl ((extEdges N).idxOf ((fullLabels N).getD p (0,0)))

def extPos (N x : Nat) : Nat := (fullLabels N).idxOf ((extEdges N).getD x (0,0))
def srcPos (N j : Nat) : Nat := (fullLabels N).idxOf (srcEdge j)

/-- Generic form of Lemma 3.4: a duplicate-free sorted list that is a permutation of
`X ++ S` is partitioned by position lookup. -/
theorem labelPartition_of {F X : List (Nat × Nat)} {nS : Nat} {Sf : Nat → Nat × Nat}
    {sidx : Nat × Nat → Option Nat}
    (hperm : F.Perm (X++(List.range nS).map Sf)) (hX : X.Nodup)
    (hs : ∀ e j, sidx e=some j ↔ j<nS ∧ Sf j=e)
    (hdisj : ∀ e, e∈X → sidx e=none) :
    LabelPartition F.length X.length nS (fun x => F.idxOf (X.getD x (0,0)))
      (fun j => F.idxOf (Sf j))
      (fun p => match sidx (F.getD p (0,0)) with
        | some j => .inr j
        | none => .inl (X.idxOf (F.getD p (0,0)))) := by
  have hSnd : ((List.range nS).map Sf).Nodup := by
    apply List.pairwise_map.mpr
    apply List.nodup_range.imp_of_mem
    intro a b ha hb hne he
    have h1 := (hs (Sf a) a).mpr ⟨List.mem_range.mp ha,rfl⟩
    have h2 := (hs (Sf a) b).mpr ⟨List.mem_range.mp hb,he.symm⟩
    exact hne (Option.some.inj (h1.symm.trans h2))
  have hnd : (X++(List.range nS).map Sf).Nodup := by
    refine List.nodup_append.mpr ⟨hX,hSnd,fun a ha b hb hab => ?_⟩
    subst hab
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    have := (hs (Sf j) j).mpr ⟨List.mem_range.mp hj,rfl⟩
    rw [hdisj _ ha] at this; simp at this
  have hF : F.Nodup := hperm.nodup_iff.mpr hnd
  have hmemF : ∀ a, a∈F ↔ a∈X ∨ a∈(List.range nS).map Sf := by
    intro a; rw [hperm.mem_iff,List.mem_append]
  refine ⟨fun x hx => ?_,fun j hj => ?_,fun p hp => ?_⟩
  · have hxm : X.getD x (0,0)∈X := by rw [getD_lt _ hx]; exact List.getElem_mem hx
    have hlt := List.idxOf_lt_length_of_mem ((hmemF _).mpr (Or.inl hxm))
    refine ⟨hlt,?_⟩
    simp only
    rw [getD_lt _ hlt,List.getElem_idxOf hlt,hdisj _ hxm,getD_lt _ hx,
      List.Nodup.idxOf_getElem hX x hx]
  · have hjm : Sf j∈(List.range nS).map Sf := List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
    have hlt := List.idxOf_lt_length_of_mem ((hmemF _).mpr (Or.inr hjm))
    refine ⟨hlt,?_⟩
    simp only
    rw [getD_lt _ hlt,List.getElem_idxOf hlt,(hs _ j).mpr ⟨hj,rfl⟩]
  · simp only
    rw [getD_lt _ hp]
    cases hsi : sidx F[p] with
    | some j =>
      obtain ⟨hj,he⟩ := (hs _ j).mp hsi
      simp only
      exact ⟨hj,by rw [he]; exact List.Nodup.idxOf_getElem hF p hp⟩
    | none =>
      simp only
      have hpm : F[p]∈X := by
        rcases (hmemF _).mp (List.getElem_mem hp) with h|h
        · exact h
        · obtain ⟨j,hj,he⟩ := List.mem_map.mp h
          have := (hs _ j).mpr ⟨List.mem_range.mp hj,he⟩
          rw [hsi] at this; simp at this
      have hlt := List.idxOf_lt_length_of_mem hpm
      refine ⟨hlt,?_⟩
      rw [getD_lt _ hlt,List.getElem_idxOf hlt]
      exact List.Nodup.idxOf_getElem hF p hp

theorem extEdges_not_src (N : Nat) (e : Nat × Nat) (he : e∈extEdges N) : srcIdx N e=none := by
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp he
  unfold srcIdx
  rw [iteF (shift_not_source N d)]

theorem fullLabels_perm (N : Nat) : (fullLabels N).Perm (extEdges N++srcEdges N) :=
  List.mergeSort_perm _ _

theorem fullLabels_length (N : Nat) : (fullLabels N).length=2697+3*N := by
  rw [(fullLabels_perm N).length_eq]; simp [extEdges_length,srcEdges]

/-- **`hLabels` discharged.** The sorted label list of the actual mesh, with
`extPos`, `srcPos`, `posLabel` read off by position, is a `LabelPartition`. -/
theorem label_partition (N : Nat) :
    LabelPartition (2697+3*N) 2697 (3*N) (extPos N) (srcPos N) (posLabel N) := by
  have h := labelPartition_of (fullLabels_perm N) (extEdges_nodup N) (srcIdx_spec N)
    (extEdges_not_src N)
  rw [fullLabels_length,extEdges_length] at h
  exact h

/-- The label list is strictly sorted in Python's tuple order, so it is the unique
sorted list of the exterior and source-internal labels. -/
theorem fullLabels_sorted (N : Nat) : (fullLabels N).Pairwise (fun a b => lexLt a b=true) := by
  have hp := List.pairwise_mergeSort (le := lexLe)
    (fun a b c h1 h2 => by
      unfold lexLe at *
      simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq] at *; omega)
    (fun a b => by
      unfold lexLe
      simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq]; omega)
    (extEdges N++srcEdges N)
  have hnd : (fullLabels N).Nodup := by
    have h := label_partition N
    have hnd' : (extEdges N++srcEdges N).Nodup := by
      refine List.nodup_append.mpr ⟨extEdges_nodup N,?_,fun a ha b hb hab => ?_⟩
      · apply List.pairwise_map.mpr
        apply List.nodup_range.imp_of_mem
        intro a b ha hb hne he
        have h1 := (srcIdx_spec N (srcEdge a) a).mpr ⟨List.mem_range.mp ha,rfl⟩
        have h2 := (srcIdx_spec N (srcEdge a) b).mpr ⟨List.mem_range.mp hb,he.symm⟩
        exact hne (Option.some.inj (h1.symm.trans h2))
      · subst hab
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
        have := (srcIdx_spec N (srcEdge j) j).mpr ⟨List.mem_range.mp hj,rfl⟩
        rw [extEdges_not_src N _ ha] at this; simp at this
    exact (fullLabels_perm N).nodup_iff.mpr hnd'
  refine (hp.and hnd).imp (fun ⟨h1,h2⟩ => ?_)
  unfold lexLe at h1; unfold lexLt
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq] at h1 ⊢
  rcases h1 with h|⟨h3,h4⟩
  · exact Or.inl h
  · right; refine ⟨h3,?_⟩
    rcases Nat.lt_or_eq_of_le h4 with h|h
    · exact h
    · exact absurd (Prod.ext h3 h) h2

/-! ### Characterization of the exterior label list (Python `exterior_edges`) -/

theorem extEdgesLit_mem (e : Nat × Nat) : e∈extEdgesLit ↔ ∃ q, q<1797 ∧ hasEdge (F0 q) e=true := by
  have hl := lengths_ok.1
  constructor
  · intro he
    obtain ⟨x,hx,rfl⟩ := List.mem_iff_getElem.mp he
    have h := inc_spec x (by omega)
    rw [E0_eq] at h; rw [getD_lt _ hx] at h
    exact ⟨_,h.1,h.2.1⟩
  · rintro ⟨q,hq,he⟩
    obtain ⟨x,hx,rfl,_⟩ := face_spec q hq e he
    rw [E0_eq]; rw [getD_lt _ (by omega)]; exact List.getElem_mem _

theorem lexLt_shift (N : Nat) (a b : Nat × Nat) (h : lexLt a b=true) :
    lexLt (shiftPair N a) (shiftPair N b)=true := by
  unfold lexLt shiftPair at *
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq] at *
  have m1 := @sh_mono N a.1 b.1
  have m2 := @sh_mono N b.1 a.1
  have m3 := @sh_mono N a.2 b.2
  have m4 := @sh_mono N b.2 a.2
  have e1 := @sh_eq N a.1 b.1
  omega

theorem hasEdge_shift_inv (N : Nat) (f : Tri) (e : Nat × Nat)
    (h : hasEdge (HistoryPlan.mapLabels (sh N) f) e=true) : ∃ d, e=shiftPair N d ∧ hasEdge f d=true := by
  unfold hasEdge HistoryPlan.mapLabels at h
  simp only [Bool.or_eq_true,beq_iff_eq,edgeOf_shift] at h
  rcases h with (rfl|rfl)|rfl
  · exact ⟨_,rfl,by unfold hasEdge; simp⟩
  · exact ⟨_,rfl,by unfold hasEdge; simp⟩
  · exact ⟨_,rfl,by unfold hasEdge; simp⟩

/-- **The exterior labels are Python's `sorted(set(edges of source-free faces))`.**
`extEdges N` is strictly sorted and its members are exactly the edges of the
source-free faces; by `sorted_unique` it is the only such list. -/
theorem extEdges_spec (N : Nat) :
    (extEdges N).Pairwise (fun a b => lexLt a b=true) ∧
    ∀ e, e∈extEdges N ↔ ∃ f, f∈extFaces N ∧ hasEdge f e=true := by
  refine ⟨?_,fun e => ?_⟩
  · unfold extEdges
    exact List.pairwise_map.mpr ((strictSorted_pairwise _ sorted_ok).imp (fun h => lexLt_shift N _ _ h))
  · unfold extEdges extFaces
    have hl := lengths_ok.2.2.1
    constructor
    · intro he
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
      obtain ⟨q,hq,hh⟩ := (extEdgesLit_mem d).mp hd
      refine ⟨HistoryPlan.mapLabels (sh N) (F0 q),List.mem_map.mpr ⟨F0 q,?_,rfl⟩,by rw [hasEdge_shift]; exact hh⟩
      unfold F0; rw [getD_lt _ (by omega)]; exact List.getElem_mem _
    · rintro ⟨f,hf,he⟩
      obtain ⟨f0,hf0,rfl⟩ := List.mem_map.mp hf
      obtain ⟨d,rfl,hd⟩ := hasEdge_shift_inv N f0 e he
      obtain ⟨q,hq,rfl⟩ := List.mem_iff_getElem.mp hf0
      refine List.mem_map.mpr ⟨d,(extEdgesLit_mem d).mpr ⟨q,by omega,?_⟩,rfl⟩
      unfold F0; rw [getD_lt _ hq]; exact hd

/-- Upper source-free faces (the first 561) are exactly those without lower vertex labels. -/
theorem upper_spec (q : Nat) (hq : q<1797) :
    q<561 ↔ ((F0 q).1<285 ∧ (F0 q).2.1<285 ∧ (F0 q).2.2<285) := by
  have h := (zipAll_spec upperOK (0,0,0) () 0 _ _ upper_ok).2 q (by rw [lengths_ok.2.2.1]; exact hq)
  simp only [Nat.zero_add,upperOK,upperQ] at h
  unfold F0
  revert h
  generalize extFaces0.getD q (0,0,0)=f
  intro h
  cases h1 : decide (q<561) <;> cases h2 : decide (f.1<285) <;> cases h3 : decide (f.2.1<285) <;>
    cases h4 : decide (f.2.2<285) <;> simp_all <;> omega

end ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
