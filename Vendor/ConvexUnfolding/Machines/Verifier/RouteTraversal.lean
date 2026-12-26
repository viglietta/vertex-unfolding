module

public import ConvexUnfolding.Machines.Verifier.EdgeRecords
public import ConvexUnfolding.Input.TraversalCompleteness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The breadth-first traversal

Input format of `traversalW`:
`pairWords (ctr n) (pairWords (encodeList (es.map edgeWordOf)) mask)`, where `n`
is the number of faces, `es` the edge records (stage-4 output format) and
`mask` the literal mask word. Output format: `encodeList (r.map visitWord)`,
where a `MaskAdapter.Visit` is six counter words
`pairWords source (pairWords order (pairWords parent (pairWords left (pairWords right edge))))`
and the order is numbered `abc,acb,bac,bca,cab,cba = 0,…,5` (`ordIdx`).

Proved here:
* `iterateWord_polyTime_ctx`: bounded iteration of a step that keeps the first
  field of its state and grows by at most `e*|context| + d` per round is
  polynomial time on every input.
* `mulWord`: registered unary product of counter lengths.
* `fromPairW_spec`, `invW_spec`: finite tables for `fromPair` and
  `Order.inverse.index`.
* `bfs_flat`: the original `bfsSteps` equals `M*n` rounds of the flattened loop
  `flatStep` that treats one (parent, edge) pair per round (pure lemma).
* `trStep_spec`: one registered round on an encoded state is `flatStep`.
* `traversalW_polyTime : PolyTime traversalW` on every input.
* `traversalW_spec`: for every mesh `m` and mask word,
  `traversalW (pairWords (ctr m.faces.length) (pairWords (encodeList (m.edges.map edgeWordOf)) mask))
     = encodeList ((MaskAdapter.traversal m mask).map visitWord)`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.RouteTraversal

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionG.EdgeWordTools
open ConvexUnfolding.SectionG.EdgeLabelSort (tailOne_polyTime)
open ConvexUnfolding.SectionG.EdgeRecords (ctr ctr_length pairWords_nil_ctr ctr_eq_nil edgeWordOf)
open ConvexUnfolding.MaskAdapter (Mesh Edge Visit rootVisit visitAt edgeAt scanEdge scanParent bfsSteps
  traversal)
open ConvexUnfolding.MaskPermutation (Order fromPair fin3_cases)

set_option linter.unusedSimpArgs false

/-! ### Iteration with a fixed context -/

theorem iter_ctx (f : Word → Word) (e d : Nat) (hctx : ∀a, firstWord (f a)=firstWord a)
    (hgrow : ∀a, (f a).length≤a.length+e*(firstWord a).length+d) :
    ∀(k : Nat) (a : Word), (iter f k a).length≤a.length+k*(e*(firstWord a).length+d) ∧
      firstWord (iter f k a)=firstWord a := by
  intro k
  induction k with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    rw [iter_succ]
    obtain ⟨h1,h2⟩ := ih (f a)
    rw [hctx] at h1 h2
    refine ⟨?_,h2⟩
    have := hgrow a
    have hk : (k+1)*(e*(firstWord a).length+d)=k*(e*(firstWord a).length+d)+(e*(firstWord a).length+d) :=
      Nat.succ_mul _ _
    omega

theorem iterateWord_polyTime_ctx (f : Word → Word) (hf : PolyTime f) (e d : Nat)
    (hctx : ∀a, firstWord (f a)=firstWord a)
    (hgrow : ∀a, (f a).length≤a.length+e*(firstWord a).length+d) : PolyTime (iterateWord f) := by
  apply iterateWord_polyTime f hf (fun L => L+L*(e*L+d))
    (PolynomialBound.identity.add (PolynomialBound.identity.mul
      (((PolynomialBound.constant e).mul PolynomialBound.identity).add (PolynomialBound.constant d))))
  intro L a b hlen i hi
  have h := (iter_ctx f e d hctx hgrow i a).1
  have hF := firstWord_length_le a
  have h2 : e*(firstWord a).length≤e*L := Nat.mul_le_mul_left _ (by omega)
  have h1 : i*(e*(firstWord a).length+d)≤L*(e*L+d) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem iter_add (f : Word → Word) (p q : Nat) (x : Word) : iter f (p+q) x=iter f q (iter f p x) := by
  induction p generalizing x with
  | zero => simp
  | succ p ih =>
    rw [show p+1+q=(p+q)+1 by omega,iter_succ,iter_succ,ih]

/-! ### Unary product -/

theorem appendWord_length_le (a : Word) : (appendWord a).length≤(firstWord a).length+(secondWord a).length := by
  cases h : StackPair.decodePair a with
  | none => simp [appendWord,PairArithmetic.wordFunction,h]
  | some p =>
    rcases p with ⟨x,y⟩
    have hw := (StackPair.decodePair_eq_some_iff a x y).mp h
    subst hw
    simp

def mulStep : Word → Word := pairWith firstWord appendWord

theorem iter_mulStep (u : Word) : ∀(k : Nat) (acc : Word),
    iter mulStep k (pairWords u acc)=pairWords u (iter (fun a => u++a) k acc)
  | 0, _ => rfl
  | k+1, acc => by
    rw [iter_succ,iter_succ]
    simp only [mulStep,pairWith,firstWord_pair,appendWord_pair]
    exact iter_mulStep u k (u++acc)

theorem iter_append_length (u : Word) : ∀(k : Nat) (acc : Word),
    (iter (fun a => u++a) k acc).length=acc.length+k*u.length
  | 0, _ => by simp
  | k+1, acc => by
    rw [iter_succ,iter_append_length u k,List.length_append,Nat.succ_mul]; omega

/-- A word of length `|a|*|b|` on `pairWords a b`. -/
def mulWord (w : Word) : Word :=
  secondWord (iterateWord mulStep (pairWith (fun w => pairWords (firstWord w) []) secondWord w))

theorem mulWord_length (a b : Word) : (mulWord (pairWords a b)).length=a.length*b.length := by
  simp only [mulWord,pairWith,firstWord_pair,secondWord_pair,iterateWord_pair,iter_mulStep,
    iter_append_length]
  simp [Nat.mul_comm]

theorem mulWord_polyTime : PolyTime mulWord := by
  have hs : PolyTime mulStep := pairWith_polyTime _ _ firstWord_polyTime appendWord_polyTime
  have hi := iterateWord_polyTime_ctx mulStep hs 1 1 (fun a => by simp [mulStep,pairWith]) (by
    intro a
    have h1 := appendWord_length_le a
    have h2 := pair_lengths a
    simp only [mulStep,pairWith,Complexity.pairWords_length]
    omega)
  exact polyTime_comp (g:=secondWord) secondWord_polyTime (polyTime_comp (g:=iterateWord mulStep) hi
    (pairWith_polyTime _ _ (tailOne_polyTime _ firstWord_polyTime) secondWord_polyTime))

/-- Unary length of an encoded list. -/
def countStep (w : Word) : Word := pairWords [] (firstWord w)

def countW (w : Word) : Word := foldWord countStep (pairWords [] w)

theorem countW_polyTime : PolyTime countW :=
  polyTime_comp (g:=foldWord countStep)
    (foldWord_polyTime countStep (pair_const_polyTime _ _ firstWord_polyTime) 0 1 (by
      intro acc x; simp [countStep,Complexity.pairWords_length]; omega))
    (pair_const_polyTime _ _ polyTime_id)

theorem countW_spec (xs : List Word) : countW (encodeList xs)=ctr xs.length := by
  have h : ∀(ys : List Word) (k : Nat), ys.foldl (fun a x => countStep (pairWords a x)) (ctr k)=
      ctr (k+ys.length) := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih =>
      intro k
      rw [List.foldl_cons]
      have hs : countStep (pairWords (ctr k) y)=ctr (k+1) := by simp [countStep,pairWords_nil_ctr]
      rw [hs,ih]; simp only [List.length_cons]; congr 1; omega
  simp only [countW]
  rw [show ([] : Word)=ctr 0 from rfl,foldWord_spec,h]
  simp

/-! ### Orders and visits as words -/

def ordIdx : Order → Nat
  | .abc => 0 | .acb => 1 | .bac => 2 | .bca => 3 | .cab => 4 | .cba => 5

def visitWord (v : Visit) : Word :=
  pairWords (ctr v.source) (pairWords (ctr (ordIdx v.order)) (pairWords (ctr v.parent)
    (pairWords (ctr v.left.val) (pairWords (ctr v.right.val) (ctr v.edge)))))

theorem visitWord_ne_nil (v : Visit) : visitWord v≠[] := pairWords_ne_nil _ _

theorem edgeWordOf_ne_nil (E : Edge) : edgeWordOf E≠[] := pairWords_ne_nil _ _

/-- `3*|a|+|b|` cells on `pairWords a b`. -/
def idx3 (w : Word) : Word :=
  appendWord (pairWords (firstWord w) (appendWord (pairWords (firstWord w)
    (appendWord (pairWords (firstWord w) (secondWord w))))))

theorem idx3_pair (a b : Word) : idx3 (pairWords a b)=a++(a++(a++b)) := by simp [idx3]

theorem idx3_polyTime : PolyTime idx3 :=
  polyTime_comp (g:=appendWord) appendWord_polyTime (pairWith_polyTime _ _ firstWord_polyTime
    (polyTime_comp (g:=appendWord) appendWord_polyTime (pairWith_polyTime _ _ firstWord_polyTime
      (polyTime_comp (g:=appendWord) appendWord_polyTime
        (pairWith_polyTime _ _ firstWord_polyTime secondWord_polyTime)))))

/-- Look up a fixed table at index `3*|a|+|b|`. -/
def tableW (tbl : List Word) (w : Word) : Word := nthWord (pairWords (encodeList tbl) (idx3 w))

theorem tableW_polyTime (tbl : List Word) : PolyTime (tableW tbl) :=
  polyTime_comp (g:=nthWord) nthWord_polyTime (pair_const_polyTime _ _ idx3_polyTime)

theorem tableW_pair (tbl : List Word) (a b : Word) :
    tableW tbl (pairWords a b)=tbl.getD (3*a.length+b.length) [] := by
  simp only [tableW,idx3_pair,nthWord_spec,List.length_append]
  congr 1; omega

def fromPairTable : List Word := [ctr 1,ctr 0,ctr 1,ctr 2,ctr 3,ctr 3,ctr 4,ctr 5,ctr 5]

def fromPairW : Word → Word := tableW fromPairTable

theorem fromPairW_spec (a b : Fin 3) :
    fromPairW (pairWords (ctr a.val) (ctr b.val))=ctr (ordIdx (fromPair a b)) := by
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    simp [fromPairW,tableW_pair,fromPairTable,fromPair,ordIdx]

def ordOf : Nat → Order
  | 0 => .abc | 1 => .acb | 2 => .bac | 3 => .bca | 4 => .cab | _ => .cba

def invTable : List Word :=
  [ctr 0,ctr 1,ctr 2, ctr 0,ctr 2,ctr 1, ctr 1,ctr 0,ctr 2, ctr 2,ctr 0,ctr 1, ctr 1,ctr 2,ctr 0,
   ctr 2,ctr 1,ctr 0]

def invW : Word → Word := tableW invTable

theorem invW_spec (o : Order) (p : Fin 3) :
    invW (pairWords (ctr (ordIdx o)) (ctr p.val))=ctr (o.inverse.index p).val := by
  cases o <;> rcases fin3_cases p with rfl | rfl | rfl <;>
    simp [invW,tableW_pair,invTable,ordIdx,Order.inverse,Order.index,Order.first,Order.second,Order.third]

/-! ### The flattened loop (pure lemmas) -/

theorem scanEdge_eq (m : Mesh) (mask : Word) (parent : Nat) (r : List Visit) (ei : Nat) :
    scanEdge m mask parent r ei=
      if mask.getD ei false=true then
        (if (edgeAt m ei).face0=(visitAt r parent).source then
          (if r.any (fun v => v.source==(edgeAt m ei).face1) then r
           else r++[⟨(edgeAt m ei).face1,fromPair (edgeAt m ei).left1 (edgeAt m ei).right1,parent,
             (visitAt r parent).order.inverse.index (edgeAt m ei).left0,
             (visitAt r parent).order.inverse.index (edgeAt m ei).right0,ei⟩])
         else if (edgeAt m ei).face1=(visitAt r parent).source then
          (if r.any (fun v => v.source==(edgeAt m ei).face0) then r
           else r++[⟨(edgeAt m ei).face0,fromPair (edgeAt m ei).left0 (edgeAt m ei).right0,parent,
             (visitAt r parent).order.inverse.index (edgeAt m ei).left1,
             (visitAt r parent).order.inverse.index (edgeAt m ei).right1,ei⟩])
         else r)
      else r := by
  unfold scanEdge
  generalize mask.getD ei false=b
  cases b
  · simp only [Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
  · simp only [Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
    by_cases h0 : (edgeAt m ei).face0=(visitAt r parent).source
    · simp only [h0,ite_true]
    · by_cases h1 : (edgeAt m ei).face1=(visitAt r parent).source
      · simp only [h0,h1,ite_true,ite_false]
      · simp only [h0,h1,ite_false]

theorem scanEdge_length (m : Mesh) (mask : Word) (parent : Nat) (r : List Visit) (ei : Nat) :
    r.length≤(scanEdge m mask parent r ei).length := by
  rw [scanEdge_eq]
  repeat' split
  all_goals simp

/-- One (parent, edge) pair per round; wrap to the next parent after the last edge. -/
def flatStep (m : Mesh) (mask : Word) (st : Nat × Nat × List Visit) : Nat × Nat × List Visit :=
  (if st.2.1+1<m.edges.length then st.1 else st.1+1,
   if st.2.1+1<m.edges.length then st.2.1+1 else 0,
   if st.1<st.2.2.length then scanEdge m mask st.1 st.2.2 st.2.1 else st.2.2)

def iterF {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | n+1, a => iterF f n (f a)

theorem iterF_add {α : Type} (f : α → α) (p q : Nat) (x : α) : iterF f (p+q) x=iterF f q (iterF f p x) := by
  induction p generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ p ih => rw [show p+1+q=(p+q)+1 by omega]; exact ih (f x)

theorem flat_block (m : Mesh) (mask : Word) (i : Nat) : ∀(k ei : Nat) (r : List Visit),
    ei+(k+1)=m.edges.length →
      iterF (flatStep m mask) (k+1) (i,ei,r)=
        (i+1,0,if i<r.length then (List.range' ei (k+1)).foldl (fun s e => scanEdge m mask i s e) r else r) := by
  intro k
  induction k with
  | zero =>
    intro ei r h
    have hw : ¬ei+1<m.edges.length := by omega
    simp [iterF,flatStep,hw]
  | succ k ih =>
    intro ei r h
    have hw : ei+1<m.edges.length := by omega
    show iterF (flatStep m mask) (k+1) (flatStep m mask (i,ei,r))=_
    have hs : flatStep m mask (i,ei,r)=
        (i,ei+1,if i<r.length then scanEdge m mask i r ei else r) := by simp [flatStep,hw]
    rw [hs,ih (ei+1) _ (by omega)]
    by_cases hi : i<r.length
    · have hl := scanEdge_length m mask i r ei
      simp [hi,show i<(scanEdge m mask i r ei).length by omega,List.range'_succ]
    · simp [hi]

theorem scanParent_eq (m : Mesh) (mask : Word) (i : Nat) (r : List Visit) :
    scanParent m mask i r=if i<r.length then
      (List.range' 0 m.edges.length).foldl (fun s e => scanEdge m mask i s e) r else r := by
  simp [scanParent,List.range_eq_range']

theorem bfs_flat (m : Mesh) (mask : Word) (hM : 0<m.edges.length) : ∀(k i : Nat) (r : List Visit),
    iterF (flatStep m mask) (m.edges.length*k) (i,0,r)=(i+k,0,bfsSteps m mask k i r) := by
  intro k
  induction k with
  | zero => intro i r; simp [iterF,bfsSteps]
  | succ k ih =>
    intro i r
    obtain ⟨M,hM'⟩ : ∃M, m.edges.length=M+1 := ⟨m.edges.length-1,by omega⟩
    rw [show m.edges.length*(k+1)=(M+1)+m.edges.length*k by rw [Nat.mul_succ,hM']; omega,iterF_add,
      flat_block m mask i M 0 r (by omega),ih]
    simp only [bfsSteps,scanParent_eq,hM']
    rw [show i+1+k=i+(k+1) by omega]

theorem bfs_noEdges (m : Mesh) (mask : Word) (hM : m.edges.length=0) :
    ∀(k i : Nat) (r : List Visit), bfsSteps m mask k i r=r := by
  intro k
  induction k with
  | zero => intro i r; rfl
  | succ k ih =>
    intro i r
    simp only [bfsSteps,scanParent_eq,hM]
    rw [ih]
    split <;> rfl

/-! ### The registered round -/

def aMask (a : Word) : Word := firstWord (firstWord a)
def aN (a : Word) : Word := firstWord (secondWord (firstWord a))
def aE (a : Word) : Word := secondWord (secondWord (firstWord a))
def aI (a : Word) : Word := firstWord (secondWord a)
def aEi (a : Word) : Word := firstWord (secondWord (secondWord a))
def aR (a : Word) : Word := secondWord (secondWord (secondWord a))
def aX (a : Word) : Word := nthWord (pairWords (aE a) (aEi a))
def aP (a : Word) : Word := nthWord (pairWords (aR a) (aI a))

theorem aMask_polyTime : PolyTime aMask := firstWord_polyTime.comp firstWord_polyTime
theorem aE_polyTime : PolyTime aE := secondWord_polyTime.comp (secondWord_polyTime.comp firstWord_polyTime)
theorem aI_polyTime : PolyTime aI := firstWord_polyTime.comp secondWord_polyTime
theorem aEi_polyTime : PolyTime aEi := firstWord_polyTime.comp (secondWord_polyTime.comp secondWord_polyTime)
theorem aR_polyTime : PolyTime aR := secondWord_polyTime.comp (secondWord_polyTime.comp secondWord_polyTime)
theorem aX_polyTime : PolyTime aX :=
  polyTime_comp (g:=nthWord) nthWord_polyTime (pairWith_polyTime _ _ aE_polyTime aEi_polyTime)
theorem aP_polyTime : PolyTime aP :=
  polyTime_comp (g:=nthWord) nthWord_polyTime (pairWith_polyTime _ _ aR_polyTime aI_polyTime)

/-- Field `k` (1 to 6) of a six-field record. -/
def q1 (x : Word) : Word := firstWord x
def q2 (x : Word) : Word := firstWord (secondWord x)
def q3 (x : Word) : Word := firstWord (secondWord (secondWord x))
def q4 (x : Word) : Word := firstWord (secondWord (secondWord (secondWord x)))
def q5 (x : Word) : Word := firstWord (secondWord (secondWord (secondWord (secondWord x))))
def q6 (x : Word) : Word := secondWord (secondWord (secondWord (secondWord (secondWord x))))

theorem s1_polyTime : PolyTime (fun x => secondWord x) := secondWord_polyTime
theorem s2_polyTime : PolyTime (fun x => secondWord (secondWord x)) := secondWord_polyTime.comp s1_polyTime
theorem s3_polyTime : PolyTime (fun x => secondWord (secondWord (secondWord x))) :=
  secondWord_polyTime.comp s2_polyTime
theorem s4_polyTime : PolyTime (fun x => secondWord (secondWord (secondWord (secondWord x)))) :=
  secondWord_polyTime.comp s3_polyTime
theorem q1_polyTime : PolyTime q1 := firstWord_polyTime
theorem q2_polyTime : PolyTime q2 := firstWord_polyTime.comp s1_polyTime
theorem q3_polyTime : PolyTime q3 := firstWord_polyTime.comp s2_polyTime
theorem q4_polyTime : PolyTime q4 := firstWord_polyTime.comp s3_polyTime
theorem q5_polyTime : PolyTime q5 := firstWord_polyTime.comp s4_polyTime
theorem q6_polyTime : PolyTime q6 := secondWord_polyTime.comp s4_polyTime

theorem qcomp (q : Word → Word) (f : Word → Word) (hq : PolyTime q) (hf : PolyTime f) :
    PolyTime (fun a => q (f a)) := polyTime_comp (g:=q) hq hf

def tF0 (a : Word) : Word := q1 (aX a)
def tF1 (a : Word) : Word := q2 (aX a)
def tL0 (a : Word) : Word := q3 (aX a)
def tR0 (a : Word) : Word := q4 (aX a)
def tL1 (a : Word) : Word := q5 (aX a)
def tR1 (a : Word) : Word := q6 (aX a)
def tPsrc (a : Word) : Word := q1 (aP a)
def tPord (a : Word) : Word := q2 (aP a)

def tB0 (a : Word) : Word := lenEq (pairWords (tF0 a) (tPsrc a))
def tB1 (a : Word) : Word := lenEq (pairWords (tF1 a) (tPsrc a))
def tF : Word → Word := condWord tB0 tF1 tF0
def tPa : Word → Word := condWord tB0 tL0 tL1
def tPb : Word → Word := condWord tB0 tR0 tR1
def tCa : Word → Word := condWord tB0 tL1 tL0
def tCb : Word → Word := condWord tB0 tR1 tR0

def tMask (a : Word) : Word := RegisteredWordViews.headWord (dropCells (pairWords (aMask a) (aEi a)))

/-- `[|f| = |source v|]` on `pairWords f v`. -/
def srcEqW (w : Word) : Word := lenEq (pairWords (firstWord w) (firstWord (secondWord w)))

theorem srcEqW_polyTime : PolyTime srcEqW :=
  polyTime_comp (g:=lenEq) lenEq_polyTime (pairWith_polyTime _ _ firstWord_polyTime q2_polyTime)

def tPresent (a : Word) : Word := anyWith srcEqW (pairWords (tF a) (aR a))

def tNv (a : Word) : Word :=
  pairWords (tF a) (pairWords (fromPairW (pairWords (tCa a) (tCb a))) (pairWords (aI a)
    (pairWords (invW (pairWords (tPord a) (tPa a))) (pairWords (invW (pairWords (tPord a) (tPb a))) (aEi a)))))

def tAdd : Word → Word :=
  combine (· && ·) tMask (combine (fun b p => b && !p) (combine (· || ·) tB0 tB1) tPresent)

def tScan : Word → Word := condWord tAdd (fun a => appendWord (pairWords (aR a) (pairWords (tNv a) []))) aR

def tActive (a : Word) : Word := nonemptyWord (aP a)
def tR' : Word → Word := condWord tActive tScan aR
def tEiN (a : Word) : Word := pairWords [] (aEi a)
def tWrap : Word → Word :=
  combine (fun b _ => !b) (fun a => nonemptyWord (nthWord (pairWords (aE a) (tEiN a))))
    RegisteredBooleanWords.emptyWord
def tI' : Word → Word := condWord tWrap (succWord aI) aI
def tEi' : Word → Word := condWord tWrap (constWord []) tEiN
def tData : Word → Word := pairWith tI' (pairWith tEi' tR')

def trPad : Word := List.replicate 26 false

def tBound (a : Word) : Word :=
  pairWords trPad (pairWords (firstWord a) (pairWords (firstWord a) (pairWords (firstWord a)
    (pairWords (firstWord a) (pairWords (firstWord a) (secondWord a))))))

def trStep : Word → Word := pairWith firstWord (guardWord tData tBound secondWord)

theorem tData_polyTime : PolyTime tData := by
  have hX : ∀q : Word → Word, PolyTime q → PolyTime (fun a => q (aX a)) := fun q hq => qcomp q aX hq aX_polyTime
  have hF0 : PolyTime tF0 := hX q1 q1_polyTime
  have hF1 : PolyTime tF1 := hX q2 q2_polyTime
  have hL0 : PolyTime tL0 := hX q3 q3_polyTime
  have hR0 : PolyTime tR0 := hX q4 q4_polyTime
  have hL1 : PolyTime tL1 := hX q5 q5_polyTime
  have hR1 : PolyTime tR1 := hX q6 q6_polyTime
  have hPs : PolyTime tPsrc := qcomp q1 aP q1_polyTime aP_polyTime
  have hPo : PolyTime tPord := qcomp q2 aP q2_polyTime aP_polyTime
  have hB0 : PolyTime tB0 := polyTime_comp (g:=lenEq) lenEq_polyTime (pairWith_polyTime _ _ hF0 hPs)
  have hB1 : PolyTime tB1 := polyTime_comp (g:=lenEq) lenEq_polyTime (pairWith_polyTime _ _ hF1 hPs)
  have hF : PolyTime tF := condWord_polyTime _ _ _ hB0 hF1 hF0
  have hPa : PolyTime tPa := condWord_polyTime _ _ _ hB0 hL0 hL1
  have hPb : PolyTime tPb := condWord_polyTime _ _ _ hB0 hR0 hR1
  have hCa : PolyTime tCa := condWord_polyTime _ _ _ hB0 hL1 hL0
  have hCb : PolyTime tCb := condWord_polyTime _ _ _ hB0 hR1 hR0
  have hM : PolyTime tMask := polyTime_comp (g:=RegisteredWordViews.headWord) RegisteredWordViews.headWord_polyTime
    (polyTime_comp (g:=dropCells) dropCells_polyTime (pairWith_polyTime _ _ aMask_polyTime aEi_polyTime))
  have hPr : PolyTime tPresent := polyTime_comp (g:=anyWith srcEqW) (anyWith_polyTime _ srcEqW_polyTime)
    (pairWith_polyTime _ _ hF aR_polyTime)
  have hinv : ∀g : Word → Word, PolyTime g → PolyTime (fun a => invW (pairWords (tPord a) (g a))) :=
    fun g hg => polyTime_comp (g:=invW) (tableW_polyTime _) (pairWith_polyTime _ _ hPo hg)
  have hNv : PolyTime tNv := pairWith_polyTime _ _ hF (pairWith_polyTime _ _
    (polyTime_comp (g:=fromPairW) (tableW_polyTime _) (pairWith_polyTime _ _ hCa hCb))
    (pairWith_polyTime _ _ aI_polyTime (pairWith_polyTime _ _ (hinv _ hPa)
      (pairWith_polyTime _ _ (hinv _ hPb) aEi_polyTime))))
  have hAdd : PolyTime tAdd := combine_polyTime _ _ _ hM (combine_polyTime _ _ _
    (combine_polyTime _ _ _ hB0 hB1) hPr)
  have hScan : PolyTime tScan := condWord_polyTime _ _ _ hAdd
    (polyTime_comp (g:=appendWord) appendWord_polyTime (pairWith_polyTime _ _ aR_polyTime
      (tailOne_polyTime _ hNv))) aR_polyTime
  have hR' : PolyTime tR' := condWord_polyTime _ _ _
    (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime aP_polyTime) hScan aR_polyTime
  have hEiN : PolyTime tEiN := pair_const_polyTime _ _ aEi_polyTime
  have hW : PolyTime tWrap := combine_polyTime _ _ _
    (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime (polyTime_comp (g:=nthWord) nthWord_polyTime
      (pairWith_polyTime _ _ aE_polyTime hEiN))) RegisteredBooleanWords.emptyWord_polyTime
  exact pairWith_polyTime _ _ (condWord_polyTime _ _ _ hW (succWord_polyTime _ aI_polyTime) aI_polyTime)
    (pairWith_polyTime _ _ (condWord_polyTime _ _ _ hW (constWord_polyTime _) hEiN) hR')

theorem trStep_polyTime : PolyTime trStep :=
  pairWith_polyTime _ _ firstWord_polyTime (guardWord_polyTime _ _ _ tData_polyTime
    (pair_const_polyTime _ _ (pairWith_polyTime _ _ firstWord_polyTime (pairWith_polyTime _ _ firstWord_polyTime
      (pairWith_polyTime _ _ firstWord_polyTime (pairWith_polyTime _ _ firstWord_polyTime
        (pairWith_polyTime _ _ firstWord_polyTime secondWord_polyTime)))))) secondWord_polyTime)

theorem trStep_ctx (a : Word) : firstWord (trStep a)=firstWord a := by simp [trStep,pairWith]

theorem trStep_growth (a : Word) : (trStep a).length≤a.length+10*(firstWord a).length+59 := by
  have h := guardWord_length tData tBound secondWord a
  have hp := pair_lengths a
  simp only [tBound,trPad,Complexity.pairWords_length,List.length_replicate] at h
  simp only [trStep,pairWith,Complexity.pairWords_length]
  omega

/-! ### Meaning of one round -/

def ctxW (m : Mesh) (mask : Word) (n : Nat) : Word :=
  pairWords mask (pairWords (ctr n) (encodeList (m.edges.map edgeWordOf)))

def stW (m : Mesh) (mask : Word) (n : Nat) (st : Nat × Nat × List Visit) : Word :=
  pairWords (ctxW m mask n) (pairWords (ctr st.1) (pairWords (ctr st.2.1) (encodeList (st.2.2.map visitWord))))

theorem getD_map_lt {α : Type} (g : α → Word) (xs : List α) (i : Nat) (h : i<xs.length) :
    (xs.map g).getD i []=g xs[i] := by
  simp [List.getD_eq_getElem?_getD,h]

theorem getD_map_ge {α : Type} (g : α → Word) (xs : List α) (i : Nat) (h : xs.length≤i) :
    (xs.map g).getD i []=[] := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]

theorem dropCells_head (mask : Word) (k : Nat) :
    RegisteredWordViews.headWord (dropCells (pairWords mask (ctr k)))=[mask.getD k false] := by
  simp only [RegisteredWordViews.headWord_spec,dropCells_pair,ctr_length]
  congr 1
  simp [List.headD_eq_head?_getD,List.head?_drop,List.getD_eq_getElem?_getD]

theorem visitAt_eq (r : List Visit) (i : Nat) (h : i<r.length) : visitAt r i=r[i] := by
  simp [visitAt,List.getD_eq_getElem?_getD,h]

theorem edgeAt_eq (m : Mesh) (ei : Nat) (h : ei<m.edges.length) : edgeAt m ei=m.edges[ei] := by
  simp [edgeAt,List.getD_eq_getElem?_getD,h]

theorem srcEq_any (f : Nat) (r : List Visit) :
    anyWith srcEqW (pairWords (ctr f) (encodeList (r.map visitWord)))=[r.any (fun v => v.source==f)] := by
  rw [anyWith_spec,List.any_map]
  apply congrArg (fun b => [b])
  apply congrArg (List.any r)
  funext v
  simp only [Function.comp,srcEqW,firstWord_pair,secondWord_pair,visitWord,lenEq_pair,ctr_length,
    List.headD_cons]
  by_cases h : f=v.source
  · simp [h]
  · have h' : ¬v.source=f := fun e => h e.symm
    simp [h,h']

theorem tScan_spec (m : Mesh) (mask : Word) (n i ei : Nat) (r : List Visit)
    (hi : i<r.length) (hei : ei<m.edges.length) :
    tScan (stW m mask n (i,ei,r))=encodeList ((scanEdge m mask i r ei).map visitWord) := by
  have hX : aX (stW m mask n (i,ei,r))=edgeWordOf m.edges[ei] := by
    simp only [aX,aE,aEi,stW,ctxW,firstWord_pair,secondWord_pair,nthWord_spec,ctr_length]
    exact getD_map_lt _ _ _ hei
  have hP : aP (stW m mask n (i,ei,r))=visitWord r[i] := by
    simp only [aP,aR,aI,stW,firstWord_pair,secondWord_pair,nthWord_spec,ctr_length]
    exact getD_map_lt _ _ _ hi
  have hR : aR (stW m mask n (i,ei,r))=encodeList (r.map visitWord) := by simp [aR,stW]
  have hI : aI (stW m mask n (i,ei,r))=ctr i := by simp [aI,stW]
  have hEi : aEi (stW m mask n (i,ei,r))=ctr ei := by simp [aEi,stW]
  have hM : tMask (stW m mask n (i,ei,r))=[mask.getD ei false] := by
    simp only [tMask,aMask,aEi,stW,ctxW,firstWord_pair,secondWord_pair,dropCells_head]
  rw [scanEdge_eq,edgeAt_eq m ei hei,visitAt_eq r i hi]
  generalize m.edges[ei]=E at hX
  generalize r[i]=p at hP
  have hF0 : tF0 (stW m mask n (i,ei,r))=ctr E.face0 := by simp [tF0,hX,q1,edgeWordOf]
  have hF1 : tF1 (stW m mask n (i,ei,r))=ctr E.face1 := by simp [tF1,hX,q2,edgeWordOf]
  have hL0 : tL0 (stW m mask n (i,ei,r))=ctr E.left0.val := by simp [tL0,hX,q3,edgeWordOf]
  have hR0 : tR0 (stW m mask n (i,ei,r))=ctr E.right0.val := by simp [tR0,hX,q4,edgeWordOf]
  have hL1 : tL1 (stW m mask n (i,ei,r))=ctr E.left1.val := by simp [tL1,hX,q5,edgeWordOf]
  have hR1 : tR1 (stW m mask n (i,ei,r))=ctr E.right1.val := by simp [tR1,hX,q6,edgeWordOf]
  have hPs : tPsrc (stW m mask n (i,ei,r))=ctr p.source := by simp [tPsrc,hP,q1,visitWord]
  have hPo : tPord (stW m mask n (i,ei,r))=ctr (ordIdx p.order) := by simp [tPord,hP,q2,visitWord]
  have hB0 : tB0 (stW m mask n (i,ei,r))=[decide (E.face0=p.source)] := by
    simp [tB0,hF0,hPs,lenEq_pair]
  have hB1 : tB1 (stW m mask n (i,ei,r))=[decide (E.face1=p.source)] := by
    simp [tB1,hF1,hPs,lenEq_pair]
  generalize mask.getD ei false=b at hM ⊢
  cases b
  · simp [tScan,condWord_spec,tAdd,combine_spec,hM,hR]
  · by_cases h0 : E.face0=p.source
    · have hF : tF (stW m mask n (i,ei,r))=ctr E.face1 := by simp [tF,condWord_spec,hB0,h0,hF1]
      have hPr : tPresent (stW m mask n (i,ei,r))=[r.any (fun v => v.source==E.face1)] := by
        simp only [tPresent,hF,hR,srcEq_any]
      have hNv : tNv (stW m mask n (i,ei,r))=visitWord ⟨E.face1,fromPair E.left1 E.right1,i,
          p.order.inverse.index E.left0,p.order.inverse.index E.right0,ei⟩ := by
        simp only [tNv,hF,tCa,tCb,tPa,tPb,condWord_spec,hB0,h0,decide_true,List.headD_cons,ite_true,
          hL0,hR0,hL1,hR1,hPo,hI,hEi,fromPairW_spec,invW_spec,visitWord]
      generalize r.any (fun v => v.source==E.face1)=c at hPr ⊢
      cases c
      · simp [tScan,condWord_spec,tAdd,combine_spec,hM,hB0,hB1,h0,hPr,hR,hNv,encodeList_snoc]
      · simp [tScan,condWord_spec,tAdd,combine_spec,hM,hB0,hB1,h0,hPr,hR]
    · by_cases h1 : E.face1=p.source
      · have hF : tF (stW m mask n (i,ei,r))=ctr E.face0 := by simp [tF,condWord_spec,hB0,h0,hF0]
        have hPr : tPresent (stW m mask n (i,ei,r))=[r.any (fun v => v.source==E.face0)] := by
          simp only [tPresent,hF,hR,srcEq_any]
        have hNv : tNv (stW m mask n (i,ei,r))=visitWord ⟨E.face0,fromPair E.left0 E.right0,i,
            p.order.inverse.index E.left1,p.order.inverse.index E.right1,ei⟩ := by
          simp only [tNv,hF,tCa,tCb,tPa,tPb,condWord_spec,hB0,h0,decide_false,List.headD_cons,
            Bool.false_eq_true,ite_false,hL0,hR0,hL1,hR1,hPo,hI,hEi,fromPairW_spec,invW_spec,visitWord]
        generalize r.any (fun v => v.source==E.face0)=c at hPr ⊢
        cases c
        · simp [tScan,condWord_spec,tAdd,combine_spec,hM,hB0,hB1,h0,h1,hPr,hR,hNv,encodeList_snoc]
        · simp [tScan,condWord_spec,tAdd,combine_spec,hM,hB0,hB1,h0,h1,hPr,hR]
      · simp [tScan,condWord_spec,tAdd,combine_spec,hM,hB0,hB1,h0,h1,hR]

theorem tData_spec (m : Mesh) (mask : Word) (n : Nat) (st : Nat × Nat × List Visit)
    (hei : st.2.1<m.edges.length) :
    tData (stW m mask n st)=secondWord (stW m mask n (flatStep m mask st)) := by
  obtain ⟨i,ei,r⟩ := st
  simp only at hei
  have hR : aR (stW m mask n (i,ei,r))=encodeList (r.map visitWord) := by simp [aR,stW]
  have hI : aI (stW m mask n (i,ei,r))=ctr i := by simp [aI,stW]
  have hA : tActive (stW m mask n (i,ei,r))=[decide (i<r.length)] := by
    simp only [tActive,aP,hR,hI,nthWord_spec,ctr_length,nonemptyWord_spec]
    congr 1
    by_cases hi : i<r.length
    · simp [hi,getD_map_lt _ _ _ hi,visitWord_ne_nil]
    · simp [hi,getD_map_ge _ _ _ (by omega : r.length≤i)]
  have hW : tWrap (stW m mask n (i,ei,r))=[decide ¬(ei+1<m.edges.length)] := by
    simp only [tWrap,combine_spec,tEiN,aE,aEi,stW,ctxW,firstWord_pair,secondWord_pair,pairWords_nil_ctr,
      nthWord_spec,ctr_length,nonemptyWord_spec,List.headD_cons]
    by_cases hw : ei+1<m.edges.length
    · simp [hw,getD_map_lt _ _ _ hw,edgeWordOf_ne_nil]
    · simp [hw,getD_map_ge _ _ _ (by omega : m.edges.length≤ei+1)]
  have hRp : tR' (stW m mask n (i,ei,r))=
      encodeList ((if i<r.length then scanEdge m mask i r ei else r).map visitWord) := by
    by_cases hi : i<r.length
    · simp only [tR',condWord_spec,hA,hi,decide_true,List.headD_cons,ite_true,tScan_spec m mask n i ei r hi hei]
    · simp only [tR',condWord_spec,hA,hi,decide_false,List.headD_cons,Bool.false_eq_true,ite_false,hR]
  by_cases hw : ei+1<m.edges.length
  · have hW' : tWrap (stW m mask n (i,ei,r))=[false] := by rw [hW]; simp [hw]
    simp only [tData,pairWith,tI',tEi',condWord_spec,hW',hRp,List.headD_cons,Bool.false_eq_true,ite_false]
    simp [flatStep,stW,hw,tEiN,aEi,pairWords_nil_ctr,aI]
  · have hW' : tWrap (stW m mask n (i,ei,r))=[true] := by rw [hW]; simp [hw]
    simp only [tData,pairWith,tI',tEi',condWord_spec,hW',hRp,List.headD_cons,ite_true]
    simp [flatStep,stW,hw,succWord,aI,pairWords_nil_ctr,constWord]
    rfl

theorem trStep_spec (m : Mesh) (mask : Word) (n : Nat) (st : Nat × Nat × List Visit)
    (hei : st.2.1<m.edges.length) (hi : st.1≤n) :
    trStep (stW m mask n st)=stW m mask n (flatStep m mask st) := by
  have hd := tData_spec m mask n st hei
  have hlen : (tData (stW m mask n st)).length≤(tBound (stW m mask n st)).length := by
    rw [hd]
    obtain ⟨i,ei,r⟩ := st
    simp only at hei hi
    have hlenE := encodeList_length (m.edges.map edgeWordOf)
    have hfin : ∀k : Fin 3, k.val≤2 := fun k => by omega
    have hord : ∀o : Order, ordIdx o≤5 := fun o => by cases o <;> simp [ordIdx]
    have hface : ∀(E : Edge), E∈m.edges → E.face0≤(encodeList (m.edges.map edgeWordOf)).length ∧
        E.face1≤(encodeList (m.edges.map edgeWordOf)).length := by
      intro E hE
      obtain ⟨as,bs,hsplit⟩ := List.append_of_mem hE
      rw [hsplit,List.map_append,List.map_cons,encodeList_append]
      simp only [encodeList,List.length_append,Complexity.pairWords_length,edgeWordOf,ctr_length]
      omega
    have hscan : i<r.length → (encodeList ((scanEdge m mask i r ei).map visitWord)).length≤
        (encodeList (r.map visitWord)).length+10*(encodeList (m.edges.map edgeWordOf)).length+4*n+47 := by
      intro hr
      have hlenE' : m.edges.length≤(encodeList (m.edges.map edgeWordOf)).length := by
        simpa using hlenE
      rw [scanEdge_eq,edgeAt_eq m ei hei]
      have hE := hface _ (List.getElem_mem hei)
      generalize m.edges[ei]=E at hE ⊢
      generalize visitAt r i=p
      have := hfin (p.order.inverse.index E.left0)
      have := hfin (p.order.inverse.index E.right0)
      have := hfin (p.order.inverse.index E.left1)
      have := hfin (p.order.inverse.index E.right1)
      have := hord (fromPair E.left1 E.right1)
      have := hord (fromPair E.left0 E.right0)
      repeat' split
      all_goals (try simp only [List.map_append,List.map_cons,List.map_nil,encodeList_append,encodeList,
        List.length_append,Complexity.pairWords_length,visitWord,ctr_length,List.length_nil])
      all_goals omega
    simp only [flatStep,stW,ctxW,tBound,trPad,secondWord_pair,firstWord_pair,Complexity.pairWords_length,
      ctr_length,List.length_replicate]
    by_cases hr : i<r.length
    · have := hscan hr
      by_cases hw : ei+1<m.edges.length
      · simp only [hw,hr,ite_true]; omega
      · simp only [hw,hr,ite_true,ite_false]; omega
    · by_cases hw : ei+1<m.edges.length
      · simp only [hw,hr,ite_true,ite_false]; omega
      · simp only [hw,hr,ite_false]; omega
  simp only [trStep,pairWith,guardWord_eq _ _ _ _ hlen,hd]
  simp [stW]

/-! ### Iterating the round -/

theorem iter_eq_iterF (f : Word → Word) (k : Nat) (a : Word) : iter f k a=iterF f k a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => exact ih (f a)

theorem word_block (m : Mesh) (mask : Word) (n i : Nat) (hi : i<n) : ∀(k ei : Nat) (r : List Visit),
    ei+(k+1)=m.edges.length →
      iter trStep (k+1) (stW m mask n (i,ei,r))=stW m mask n (iterF (flatStep m mask) (k+1) (i,ei,r)) := by
  intro k
  induction k with
  | zero =>
    intro ei r h
    rw [iter_succ,iter_zero,trStep_spec m mask n _ (by simp; omega) (by simp; omega)]
    rfl
  | succ k ih =>
    intro ei r h
    have hw : ei+1<m.edges.length := by omega
    rw [iter_succ,trStep_spec m mask n _ (by simp; omega) (by simp; omega)]
    have hs : flatStep m mask (i,ei,r)=(i,ei+1,if i<r.length then scanEdge m mask i r ei else r) := by
      simp [flatStep,hw]
    rw [hs,ih (ei+1) _ (by omega)]
    show _=stW m mask n (iterF (flatStep m mask) (k+1) (flatStep m mask (i,ei,r)))
    rw [hs]

theorem word_bfs (m : Mesh) (mask : Word) (n : Nat) (hM : 0<m.edges.length) : ∀(k i : Nat) (r : List Visit),
    i+k≤n → iter trStep (m.edges.length*k) (stW m mask n (i,0,r))=stW m mask n (i+k,0,bfsSteps m mask k i r) := by
  intro k
  induction k with
  | zero => intro i r _; simp [bfsSteps]
  | succ k ih =>
    intro i r hk
    obtain ⟨M,hM'⟩ : ∃M, m.edges.length=M+1 := ⟨m.edges.length-1,by omega⟩
    rw [show m.edges.length*(k+1)=(M+1)+m.edges.length*k by rw [Nat.mul_succ,hM']; omega,iter_add]
    rw [word_block m mask n i (by omega) M 0 r (by omega),flat_block m mask i M 0 r (by omega)]
    rw [show (if i<r.length then (List.range' 0 (M+1)).foldl (fun s e => scanEdge m mask i s e) r else r)=
      scanParent m mask i r by rw [scanParent_eq,hM']]
    rw [ih (i+1) _ (by omega)]
    simp only [bfsSteps]
    congr 2; omega

/-! ### The stage program -/

def rootWord : Word := visitWord rootVisit

/-- Initial state: context `pairWords mask (pairWords nC edges)`, parent 0, edge 0, `[rootVisit]`. -/
def trInit (w : Word) : Word :=
  pairWords (pairWords (secondWord (secondWord w)) (pairWords (firstWord w) (firstWord (secondWord w))))
    (pairWords [] (pairWords [] (pairWords rootWord [])))

def trCount (w : Word) : Word := mulWord (pairWords (countW (firstWord (secondWord w))) (firstWord w))

def trMain (w : Word) : Word :=
  secondWord (secondWord (secondWord (iterateWord trStep (pairWith trInit trCount w))))

/-- Stage 6a: `traversal`, on `pairWords (ctr n) (pairWords edges mask)`. -/
def traversalW : Word → Word := condWord (fun w => nonemptyWord (firstWord w)) trMain (constWord [])

theorem traversalW_polyTime : PolyTime traversalW := by
  have hit := iterateWord_polyTime_ctx trStep trStep_polyTime 10 59 trStep_ctx trStep_growth
  have hinit : PolyTime trInit := pairWith_polyTime _ _
    (pairWith_polyTime _ _ s2_polyTime (pairWith_polyTime _ _ firstWord_polyTime q2_polyTime))
    (constWord_polyTime _)
  have hcount : PolyTime trCount := polyTime_comp (g:=mulWord) mulWord_polyTime
    (pairWith_polyTime _ _ (polyTime_comp (g:=countW) countW_polyTime q2_polyTime) firstWord_polyTime)
  have hmain : PolyTime trMain := polyTime_comp (g:=fun a => secondWord (secondWord (secondWord a)))
    s3_polyTime (polyTime_comp (g:=iterateWord trStep) hit (pairWith_polyTime _ _ hinit hcount))
  exact condWord_polyTime _ _ _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime firstWord_polyTime)
    hmain (constWord_polyTime _)

theorem traversalW_spec (m : Mesh) (mask : Word) :
    traversalW (pairWords (ctr m.faces.length) (pairWords (encodeList (m.edges.map edgeWordOf)) mask))=
      encodeList ((traversal m mask).map visitWord) := by
  simp only [traversalW,condWord_spec,firstWord_pair,nonemptyWord_spec,traversal]
  by_cases hn : m.faces.length=0
  · have he : m.faces.isEmpty=true := List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero hn)
    simp [hn,ctr,he,constWord,encodeList]
  · have he : m.faces.isEmpty=false := by
      cases h : m.faces with
      | nil => simp [h] at hn
      | cons _ _ => rfl
    have hne : ctr m.faces.length≠[] := by rw [Ne,ctr_eq_nil]; exact hn
    simp only [hne,he,ne_eq,not_false_eq_true,decide_true,List.headD_cons,ite_true,Bool.false_eq_true,
      ite_false]
    have hinit : trInit (pairWords (ctr m.faces.length) (pairWords (encodeList (m.edges.map edgeWordOf)) mask))=
        stW m mask m.faces.length (0,0,[rootVisit]) := by
      simp [trInit,stW,ctxW,rootWord,encodeList,ctr]
    have hcnt : (trCount (pairWords (ctr m.faces.length) (pairWords (encodeList (m.edges.map edgeWordOf)) mask))).length=
        m.edges.length*m.faces.length := by
      simp [trCount,countW_spec,mulWord_length]
    simp only [trMain,pairWith,iterateWord_pair,hinit,hcnt]
    by_cases hM : 0<m.edges.length
    · rw [word_bfs m mask m.faces.length hM m.faces.length 0 [rootVisit] (by omega)]
      simp [stW]
    · have hM0 : m.edges.length=0 := by omega
      rw [hM0,Nat.zero_mul,iter_zero,bfs_noEdges m mask hM0]
      simp [stW,encodeList]

end ConvexUnfolding.SectionG.RouteTraversal
