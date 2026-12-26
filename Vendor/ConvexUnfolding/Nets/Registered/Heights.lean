module

public import ConvexUnfolding.Nets.Registered.HeightsMath
public import ConvexUnfolding.Nets.Registered.Gradients
public import ConvexUnfolding.Nets.Registered.Adapters
public import ConvexUnfolding.Nets.Heights.BaselineProgram

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The registered source samples `sourceHeights` and the registered source gradients

Module `ConvexUnfolding.Nets.Registered.Heights`.

On the input `pairWords x (1^H)` (valid `x`; `T = srcT x`, `ws = srcWeights x`, `N = |ws|`,
`L = compressionBits H`, `bits = initialBits T N L` (the precision used by
`BinarySourceAssembly.construct`; the original search accepts there, `sourceSearch_initial`), the
programs below compute the samples `SourceConstructor.sourceHeights T L ws bits` along the closed
form of `ConvexUnfolding.Nets.Registered.HeightsMath`, with **explicit sizes**:

* all integers are binary words built by registered `+`, `·`, `−`, `÷`, `isqrt`
  (sizes additive, `product_length`, `total_length`);
* `Y_i = centerY·(K−i)/K` and `wanted_i = S_i/(2^600·T·(K−i))` are fixed formulas of binary
  words (`K = 10^6·T·2^L·N`, unary `L`, `2^L` by `pow2P`);
* the suffix sums `S_i = Σ_{j≥i}(K−j)·w_j` and the height numerators are sums of encoded integer lists
  (`sumW`, a fold whose accumulator grows by at most the element length plus one); the per-index work
  is done by `Reg.mapWith` (polynomial output per element);
* `ρ_i = floorSqrt (factor (prevY i) Y_i · wanted_i) bits` is `R_i/2^bits` with
  `R_i = isqrt (num·4^bits / den)` of the registered rational `factor·wanted` (`floorSqrt_word`:
  for any representing word, sign-independent, via S's `floor_repr`);
* `H_i = (K−i)·Z_i/(2^bits·P)`, `P = Π_{t<N}(K−t)`, `Z_i = Σ_{t≤i} R_t·(P/(K−t))` (exact division).

Proved (every `PolyTime` on all input words):
* `samplesW_polyTime`;
* **`samplesW_spec`**: on every valid `x` and every height function `H`,
  `samplesW (pairWords x (1^(H x))) = encodeList sws ∧ ListRel SampleRep sws
   (SourceConstructor.sourceHeights (srcT x) (compressionBits (H x)) (srcWeights x)
     (initialBits (srcT x) |srcWeights x| (compressionBits (H x))))`;
* `sourceGradW_polyTime`, **`sourceGradW_spec`**: `sourceGradW` represents
  `referenceGradients (rootY,0) (sourceHeights …)`, and **`sourceGradW_first_tail`**: its head
  represents `firstGradient (rootY,0) samples` and its tail `tailGradients (rootY,0) samples`,
  exactly the gradients of `SourceConstructor.sourceFan` used by `construct`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg3

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.SignedRationalNormalization (encode signedValue)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList foldWord foldWord_spec foldWord_polyTime
  nonemptyWord nonemptyWord_spec nonemptyWord_polyTime dropWord dropWord_spec dropWord_polyTime
  nthWord nthWord_spec nthWord_polyTime)
open ConvexUnfolding.SectionF.SignedRationalField (productOf productOf_spec productOf_polyTime product_value
  product_length differenceOf differenceOf_spec differenceOf_polyTime)
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents qsub qmul qsub_polyTime qmul_polyTime
  qsub_represents qmul_represents)
open ConvexUnfolding.SectionI.Reg (ListRel lenW lenW_value lenW_polyTime mapWith mapWith_spec
  mapWith_polyTime catMapW catMapW_spec catMapW_polyTime ratWord ratWord_represents shiftW shiftW_spec
  shiftW_polyTime)
open ConvexUnfolding.SectionI.ReliefSelection.Programs (cst cst_value cst_polyTime mulP mulP_value
  mulP_polyTime addP addP_value addP_polyTime divP divP_value divP_polyTime encW encW_polyTime
  encW_represents pow2P pow2P_value pow2P_polyTime isqrtW isqrtW_value isqrtW_polyTime floor_repr
  canonical_length)
open ConvexUnfolding.SectionC.SourcePlacement (centerY rootY delta literalSourceY)
open ConvexUnfolding.SectionC.SourceRounding (floorSqrt floorSqrt_literal)
open ConvexUnfolding.SectionC.SourceHeightCompiler (factor)
open ConvexUnfolding.SectionI.Reg3.HM

/-! ## Rational helpers -/

/-- `floorSqrt q bits` from any word representing `q`, with no sign or reducedness premise. -/
theorem floorSqrt_word {x : Word} {q : Rat} (h : Represents x q) (bits : Nat) :
    floorSqrt q bits=((Nat.sqrt (value (firstWord (secondWord x))*2^(2*bits)/value (secondWord (secondWord x))) : Nat) : Rat)/
      (2:Rat)^bits := by
  obtain ⟨s,n,d,rfl,hd,rfl⟩ := h
  simp only [encode,firstWord_pair,secondWord_pair]
  rw [floorSqrt_literal,Nat.shiftLeft_eq]
  have hp : mkRat (Int.ofNat (value n)) (value d)=((value n : Nat):Rat)/((value d : Nat):Rat) := by
    rw [Rat.mkRat_eq_div]; rfl
  cases s with
  | false =>
    simp only [signedValue,Bool.false_eq_true,↓reduceIte]
    rw [floor_repr _ (value n) (value d) _ hd hp]
  | true =>
    simp only [signedValue,↓reduceIte]
    rw [Rat.neg_num,Rat.neg_den,Int.natAbs_neg,floor_repr _ (value n) (value d) _ hd hp]

theorem centerY_eq : centerY=((2^120+1 : Nat):Rat)/((2^120*(2^120+2) : Nat):Rat) := by
  unfold centerY delta
  push_cast
  have h : ((2:Rat)^120)≠0 := by
    have : ((2^120 : Nat) : Rat)≠0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos 120))
    push_cast at this; exact this
  grind

def cNn : Nat := 2^120+1
def cDn : Nat := 2^120*(2^120+2)

/-- Registered `factor p c = 2p(c/p)((1-c/p)/2)²`. -/
def factorW (pf cf : Word → Word) : Word → Word :=
  qmul (qmul (qmul (qmul (constWord (ratWord 2)) pf) (qmul cf (invF pf)))
      (qmul (qsub (constWord (ratWord 1)) (qmul cf (invF pf))) (invF (constWord (ratWord 2)))))
    (qmul (qsub (constWord (ratWord 1)) (qmul cf (invF pf))) (invF (constWord (ratWord 2))))

theorem factorW_polyTime (pf cf : Word → Word) (hp : PolyTime pf) (hc : PolyTime cf) : PolyTime (factorW pf cf) := by
  have h2 : PolyTime (constWord (ratWord 2)) := constWord_polyTime _
  have h1 : PolyTime (constWord (ratWord 1)) := constWord_polyTime _
  have hr : PolyTime (qmul cf (invF pf)) := qmul_polyTime _ _ hc (invF_polyTime _ hp)
  have ho : PolyTime (qmul (qsub (constWord (ratWord 1)) (qmul cf (invF pf))) (invF (constWord (ratWord 2)))) :=
    qmul_polyTime _ _ (qsub_polyTime _ _ h1 hr) (invF_polyTime _ h2)
  exact qmul_polyTime _ _ (qmul_polyTime _ _ (qmul_polyTime _ _ (qmul_polyTime _ _ h2 hp) hr) ho) ho

theorem factorW_represents (pf cf : Word → Word) (w : Word) (p c : Rat) (hp : Represents (pf w) p)
    (hc : Represents (cf w) c) : Represents (factorW pf cf w) (factor p c) := by
  have r2 : Represents (constWord (ratWord 2) w) 2 := ratWord_represents 2
  have r1 : Represents (constWord (ratWord 1) w) 1 := ratWord_represents 1
  have rr : Represents (qmul cf (invF pf) w) (c/p) := by
    have := qmul_represents (w:=w) hc (show Represents (invF pf w) (1/p) from Reg.represents_invTotal hp)
    rwa [mul_one_div] at this
  have ro : Represents (qmul (qsub (constWord (ratWord 1)) (qmul cf (invF pf))) (invF (constWord (ratWord 2))) w)
      ((1-c/p)/2) := by
    have := qmul_represents (w:=w) (qsub_represents r1 rr)
      (show Represents (invF (constWord (ratWord 2)) w) (1/2) from Reg.represents_invTotal r2)
    rwa [mul_one_div] at this
  exact qmul_represents (qmul_represents (qmul_represents (qmul_represents r2 hp) rr) ro) ro

/-! ## List arithmetic -/

def prodL : List Nat → Nat
  | [] => 1
  | a::l => a*prodL l

theorem dvd_prodL : ∀(l : List Nat) (a : Nat), a∈l → a∣prodL l := by
  intro l
  induction l with
  | nil => intro a h; simp at h
  | cons b l ih =>
    intro a h
    simp only [List.mem_cons] at h
    rcases h with rfl|h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih a h) (Nat.dvd_mul_left _ _)

theorem prodL_pos : ∀(l : List Nat), (∀a, a∈l → 0<a) → 0<prodL l := by
  intro l
  induction l with
  | nil => intro _; simp [prodL]
  | cons b l ih =>
    intro h
    exact Nat.mul_pos (h b (by simp)) (ih (fun a ha => h a (by simp [ha])))

/-- Registered product of an encoded list of binary words. -/
def prodW : Word → Word := fun w => foldWord (productOf firstWord secondWord) (pairWords [true] w)

theorem prodW_value (xs : List Word) : value (prodW (encodeList xs))=prodL (xs.map value) := by
  have h : ∀(ys : List Word) (acc : Word), value (ys.foldl (fun a x => productOf firstWord secondWord (pairWords a x)) acc)=
      value acc*prodL (ys.map value) := by
    intro ys
    induction ys with
    | nil => intro acc; simp [prodL]
    | cons y ys ih =>
      intro acc
      rw [List.foldl_cons,ih,productOf_spec,firstWord_pair,secondWord_pair,product_value]
      simp [prodL,Nat.mul_assoc]
  rw [prodW,foldWord_spec,h]
  simp [value,bit]

theorem prodW_polyTime : PolyTime prodW := by
  have hf := foldWord_polyTime (productOf firstWord secondWord)
    (productOf_polyTime _ _ firstWord_polyTime secondWord_polyTime) 1 0 (fun acc x => by
      rw [productOf_spec,firstWord_pair,secondWord_pair]
      have := product_length acc x
      omega)
  exact polyTime_comp (g:=foldWord _) hf (pairWith_polyTime _ _ (constWord_polyTime _) polyTime_id)

theorem sum_take_drop : ∀(l : List Nat) (k : Nat), l.sum=(l.take k).sum+(l.drop k).sum := by
  intro l
  induction l with
  | nil => intro k; simp
  | cons a l ih =>
    intro k
    cases k with
    | zero => simp
    | succ k => simp [ih k]; omega

theorem cast_sum (l : List Nat) : ((l.sum : Nat) : Rat)=(l.map (fun t : Nat => (t:Rat))).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem sum_div (l : List Rat) (c : Rat) : l.sum/c=(l.map (fun t => t/c)).sum := by
  induction l with
  | nil => rw [List.sum_nil,Rat.div_def,Rat.zero_mul]; rfl
  | cons a l ih => simp only [List.sum_cons,List.map_cons]; rw [← ih]; grind

/-- Values `(K − i)·w_i` along the list. -/
def tvalsAt (K : Nat) : Nat → List Nat → List Nat
  | _,[] => []
  | i,w::ws => (K-i)*w::tvalsAt K (i+1) ws

theorem tvalsAt_sum (K : Nat) : ∀(ws : List Nat) (i : Nat), (tvalsAt K i ws).sum=Sfrom K i ws := by
  intro ws
  induction ws with
  | nil => intro i; rfl
  | cons w ws ih => intro i; simp [tvalsAt,Sfrom,ih]

theorem tvalsAt_drop (K : Nat) : ∀(ws : List Nat) (i j : Nat), (tvalsAt K i ws).drop j=tvalsAt K (i+j) (ws.drop j) := by
  intro ws
  induction ws with
  | nil => intro i j; simp [tvalsAt]
  | cons w ws ih =>
    intro i j
    cases j with
    | zero => simp
    | succ j => simp only [tvalsAt,List.drop_succ_cons]; rw [ih]; congr 1; omega

theorem tvalsAt_range (K : Nat) : ∀(ws : List Nat) (i : Nat),
    (List.range ws.length).map (fun t => (K-(i+t))*ws.getD t 0)=tvalsAt K i ws := by
  intro ws
  induction ws with
  | nil => intro i; rfl
  | cons w ws ih =>
    intro i
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,tvalsAt,← ih (i+1)]
    congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp,List.getD_cons_succ,show i+(t+1)=i+1+t by omega]

/-! ## Per-index lists -/

/-- The unary index list `[1^0, …, 1^(n-1)]` from any word of length `n`. -/
def idxListOf (f : Word → Word) : Word → Word :=
  fun a => secondWord (iterateWith idxStep (constWord (pairWords [] [])) f a)

theorem idxListOf_eq (f : Word → Word) (a : Word) :
    idxListOf f a=encodeList ((List.range (f a).length).map (fun j => List.replicate j true)) := by
  simp [idxListOf,iterateWith,constWord,idx_loop]

theorem idxListOf_polyTime (f : Word → Word) (h : PolyTime f) : PolyTime (idxListOf f) :=
  polyTime_comp (g:=secondWord) secondWord_polyTime
    (iterateWith_polyTime _ _ _ idxStep_iter_polyTime (constWord_polyTime _) h)

theorem mapWith_idx (g : Word → Word) (ctx : Word) (n : Nat) :
    mapWith g (pairWords ctx (encodeList ((List.range n).map (fun j => List.replicate j true))))=
      encodeList ((List.range n).map (fun j => g (pairWords ctx (List.replicate j true)))) := by
  rw [mapWith_spec,List.map_map]; rfl

theorem getD_range_map (n t : Nat) (f : Nat → Word) (h : t<n) : ((List.range n).map f).getD t []=f t := by
  simp [List.getD,h]

theorem lr_range {β : Type} {R : Word → β → Prop} (F : Nat → Word) (G : Nat → β) (n : Nat)
    (h : ∀j, j<n → R (F j) (G j)) : ListRel R ((List.range n).map F) ((List.range n).map G) :=
  lr_map2 F G (List.range n) (fun j hj => h j (by simpa using hj))

/-! ## The context from the input `pairWords x (1^H)` -/

def xA (a : Word) : Word := firstWord a
def wsL (a : Word) : Word := weightsW (xA a)
def TwA (a : Word) : Word := targetW (xA a)
def nU (a : Word) : Word := catMapW (constWord [true]) (wsL a)
def NwA (a : Word) : Word := lenW (nU a)
/-- Unary `L = compressionBits H = 545·H + 3329`. -/
def LU : Word → Word := catF (blockOf (List.replicate 545 true) secondWord) (constWord (List.replicate 3329 true))
def trimU (f : Word → Word) : Word → Word := fun a => trim (f a)
/-- Unary `bits = initialBits T N L`. -/
def bitsU : Word → Word :=
  catF (constWord (List.replicate 2048 true)) (catF (blockOf (List.replicate 8 true) (trimU TwA))
    (catF (blockOf (List.replicate 8 true) (trimU NwA)) (blockOf (List.replicate 8 true) LU)))
/-- Binary `K = 10^6·T·2^L·N`. -/
def KwA : Word → Word := mulP (cst 1000000) (mulP TwA (mulP (pow2P LU) NwA))
def jList : Word → Word := idxListOf nU

theorem xA_polyTime : PolyTime xA := firstWord_polyTime
theorem wsL_polyTime : PolyTime wsL := polyTime_comp (g:=weightsW) weightsW_polyTime xA_polyTime
theorem TwA_polyTime : PolyTime TwA := polyTime_comp (g:=targetW) targetW_polyTime xA_polyTime
theorem nU_polyTime : PolyTime nU :=
  polyTime_comp (g:=catMapW (constWord [true]))
    (catMapW_polyTime _ (constWord_polyTime _) 0 1 (fun x => by simp [constWord])) wsL_polyTime
theorem NwA_polyTime : PolyTime NwA := polyTime_comp (g:=lenW) lenW_polyTime nU_polyTime
theorem LU_polyTime : PolyTime LU :=
  catF_polyTime _ _ (blockOf_polyTime _ _ secondWord_polyTime) (constWord_polyTime _)
theorem trimU_polyTime (f : Word → Word) (h : PolyTime f) : PolyTime (trimU f) :=
  polyTime_comp (g:=trim) trim_polyTime h
theorem bitsU_polyTime : PolyTime bitsU :=
  catF_polyTime _ _ (constWord_polyTime _) (catF_polyTime _ _
    (blockOf_polyTime _ _ (trimU_polyTime _ TwA_polyTime))
    (catF_polyTime _ _ (blockOf_polyTime _ _ (trimU_polyTime _ NwA_polyTime))
      (blockOf_polyTime _ _ LU_polyTime)))
theorem KwA_polyTime : PolyTime KwA :=
  mulP_polyTime _ _ (cst_polyTime _) (mulP_polyTime _ _ TwA_polyTime
    (mulP_polyTime _ _ (pow2P_polyTime _ LU_polyTime) NwA_polyTime))
theorem jList_polyTime : PolyTime jList := idxListOf_polyTime _ nU_polyTime

/-! ## Stage T: the list `(K − j)·w_j` -/

def tElem : Word → Word :=
  mulP (differenceOf (fun b => firstWord (firstWord b)) (fun b => lenW (secondWord b)))
    (fun b => nthWord (pairWords (secondWord (firstWord b)) (secondWord b)))

def tList : Word → Word := fun a => mapWith tElem (pairWords (pairWords (KwA a) (wsL a)) (jList a))

theorem tElem_polyTime : PolyTime tElem :=
  mulP_polyTime _ _ (differenceOf_polyTime _ _ (firstWord_polyTime.comp firstWord_polyTime)
    (polyTime_comp (g:=lenW) lenW_polyTime secondWord_polyTime))
    (polyTime_comp (g:=nthWord) nthWord_polyTime
      (pairWith_polyTime _ _ (secondWord_polyTime.comp firstWord_polyTime) secondWord_polyTime))

theorem tList_polyTime : PolyTime tList :=
  polyTime_comp (g:=mapWith tElem) (mapWith_polyTime _ tElem_polyTime)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ KwA_polyTime wsL_polyTime) jList_polyTime)

/-! ## Stage A: `Y_i` and `R_i` per index -/

def kB (b : Word) : Word := firstWord (firstWord (firstWord b))
def tB (b : Word) : Word := secondWord (firstWord (firstWord b))
def bitsB (b : Word) : Word := firstWord (secondWord (firstWord b))
def tlB (b : Word) : Word := secondWord (secondWord (firstWord b))
def jB (b : Word) : Word := secondWord b
def kmj : Word → Word := differenceOf kB (fun b => lenW (jB b))

def YwB : Word → Word := encW (mulP (cst cNn) kmj) (mulP (cst cDn) kB)
def pYwB : Word → Word :=
  condWord (fun b => nonemptyWord (jB b)) (encW (mulP (cst cNn) (addP kmj (cst 1))) (mulP (cst cDn) kB))
    (constWord (ratWord rootY))
def SwB : Word → Word := fun b => sumW (dropWord (pairWords (tlB b) (jB b)))
def wantB : Word → Word := encW SwB (mulP (cst (2^600)) (mulP tB kmj))
def qB : Word → Word := qmul (factorW pYwB YwB) wantB
def zeros2 (b : Word) : Word := shiftW (fun _ => false) (catF bitsB bitsB b)
def numQ (b : Word) : Word := firstWord (secondWord (qB b))
def denQ (b : Word) : Word := secondWord (secondWord (qB b))
def RwB : Word → Word := fun b => isqrtW (divP (catF zeros2 numQ) denQ b)
def elemA : Word → Word := pairWith YwB RwB

def ctxA (a : Word) : Word := pairWords (pairWords (KwA a) (TwA a)) (pairWords (bitsU a) (tList a))
def listA : Word → Word := fun a => mapWith elemA (pairWords (ctxA a) (jList a))

theorem kB_polyTime : PolyTime kB := firstWord_polyTime.comp (firstWord_polyTime.comp firstWord_polyTime)
theorem tB_polyTime : PolyTime tB := secondWord_polyTime.comp (firstWord_polyTime.comp firstWord_polyTime)
theorem bitsB_polyTime : PolyTime bitsB := firstWord_polyTime.comp (secondWord_polyTime.comp firstWord_polyTime)
theorem tlB_polyTime : PolyTime tlB := secondWord_polyTime.comp (secondWord_polyTime.comp firstWord_polyTime)
theorem kmj_polyTime : PolyTime kmj :=
  differenceOf_polyTime _ _ kB_polyTime (polyTime_comp (g:=lenW) lenW_polyTime secondWord_polyTime)

theorem elemA_polyTime : PolyTime elemA := by
  have hY : PolyTime YwB := encW_polyTime _ _ (mulP_polyTime _ _ (cst_polyTime _) kmj_polyTime)
    (mulP_polyTime _ _ (cst_polyTime _) kB_polyTime)
  have hP : PolyTime pYwB := condWord_polyTime _ _ _
    (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime secondWord_polyTime)
    (encW_polyTime _ _ (mulP_polyTime _ _ (cst_polyTime _) (addP_polyTime _ _ kmj_polyTime (cst_polyTime _)))
      (mulP_polyTime _ _ (cst_polyTime _) kB_polyTime)) (constWord_polyTime _)
  have hS : PolyTime SwB := polyTime_comp (g:=sumW) sumW_polyTime
    (polyTime_comp (g:=dropWord) dropWord_polyTime (pairWith_polyTime _ _ tlB_polyTime secondWord_polyTime))
  have hW : PolyTime wantB := encW_polyTime _ _ hS
    (mulP_polyTime _ _ (cst_polyTime _) (mulP_polyTime _ _ tB_polyTime kmj_polyTime))
  have hQ : PolyTime qB := qmul_polyTime _ _ (factorW_polyTime _ _ hP hY) hW
  have hz : PolyTime zeros2 := polyTime_comp (g:=shiftW (fun _ => false)) (shiftW_polyTime _)
    (catF_polyTime _ _ bitsB_polyTime bitsB_polyTime)
  have hn : PolyTime numQ := polyTime_comp (g:=fun v => firstWord (secondWord v))
    (firstWord_polyTime.comp secondWord_polyTime) hQ
  have hd : PolyTime denQ := polyTime_comp (g:=fun v => secondWord (secondWord v))
    (secondWord_polyTime.comp secondWord_polyTime) hQ
  have hR : PolyTime RwB := polyTime_comp (g:=isqrtW) isqrtW_polyTime
    (divP_polyTime _ _ (catF_polyTime _ _ hz hn) hd)
  exact pairWith_polyTime _ _ hY hR

theorem listA_polyTime : PolyTime listA :=
  polyTime_comp (g:=mapWith elemA) (mapWith_polyTime _ elemA_polyTime)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ (pairWith_polyTime _ _ KwA_polyTime TwA_polyTime)
      (pairWith_polyTime _ _ bitsU_polyTime tList_polyTime)) jList_polyTime)

/-! ## Stages B and C: heights -/

def fElem : Word → Word := differenceOf firstWord (fun b => lenW (secondWord b))
def PwA : Word → Word := fun a => prodW (mapWith fElem (pairWords (KwA a) (jList a)))

def cElem : Word → Word :=
  mulP (fun b => secondWord (nthWord (pairWords (secondWord (firstWord b)) (secondWord b))))
    (divP (fun b => firstWord (firstWord (firstWord b)))
      (differenceOf (fun b => secondWord (firstWord (firstWord b))) (fun b => lenW (secondWord b))))
def cList : Word → Word := fun a => mapWith cElem (pairWords (pairWords (pairWords (PwA a) (KwA a)) (listA a)) (jList a))

/-- Context of stage C: `((K, csum), (cList, (bits, (P, listA))))`. -/
def ctxC (a : Word) : Word :=
  pairWords (pairWords (KwA a) (sumW (cList a))) (pairWords (cList a) (pairWords (bitsU a)
    (pairWords (PwA a) (listA a))))

def cK (b : Word) : Word := firstWord (firstWord (firstWord b))
def cS (b : Word) : Word := secondWord (firstWord (firstWord b))
def cC (b : Word) : Word := firstWord (secondWord (firstWord b))
def cBits (b : Word) : Word := firstWord (secondWord (secondWord (firstWord b)))
def cP (b : Word) : Word := firstWord (secondWord (secondWord (secondWord (firstWord b))))
def cA (b : Word) : Word := secondWord (secondWord (secondWord (secondWord (firstWord b))))

def ZB : Word → Word :=
  differenceOf cS (fun b => sumW (dropWord (pairWords (cC b) (secondWord b++[true]))))
def HwB : Word → Word :=
  encW (mulP (differenceOf cK (fun b => lenW (secondWord b))) ZB) (mulP (pow2P cBits) cP)
def elemC : Word → Word :=
  pairWith (fun b => firstWord (nthWord (pairWords (cA b) (secondWord b)))) HwB

/-- **The registered source samples.** -/
def samplesW : Word → Word := fun a => mapWith elemC (pairWords (ctxC a) (jList a))

theorem PwA_polyTime : PolyTime PwA :=
  polyTime_comp (g:=prodW) prodW_polyTime (polyTime_comp (g:=mapWith fElem)
    (mapWith_polyTime _ (differenceOf_polyTime _ _ firstWord_polyTime
      (polyTime_comp (g:=lenW) lenW_polyTime secondWord_polyTime)))
    (pairWith_polyTime _ _ KwA_polyTime jList_polyTime))

theorem cList_polyTime : PolyTime cList := by
  have hc : PolyTime cElem :=
    mulP_polyTime _ _ (secondWord_polyTime.comp (polyTime_comp (g:=nthWord) nthWord_polyTime
      (pairWith_polyTime _ _ (secondWord_polyTime.comp firstWord_polyTime) secondWord_polyTime)))
      (divP_polyTime _ _ (firstWord_polyTime.comp (firstWord_polyTime.comp firstWord_polyTime))
        (differenceOf_polyTime _ _ (secondWord_polyTime.comp (firstWord_polyTime.comp firstWord_polyTime))
          (polyTime_comp (g:=lenW) lenW_polyTime secondWord_polyTime)))
  exact polyTime_comp (g:=mapWith cElem) (mapWith_polyTime _ hc)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ (pairWith_polyTime _ _ PwA_polyTime KwA_polyTime)
      listA_polyTime) jList_polyTime)

theorem samplesW_polyTime : PolyTime samplesW := by
  have hctx : PolyTime ctxC :=
    pairWith_polyTime _ _ (pairWith_polyTime _ _ KwA_polyTime (polyTime_comp (g:=sumW) sumW_polyTime cList_polyTime))
      (pairWith_polyTime _ _ cList_polyTime (pairWith_polyTime _ _ bitsU_polyTime
        (pairWith_polyTime _ _ PwA_polyTime listA_polyTime)))
  have p1 : PolyTime cK := firstWord_polyTime.comp (firstWord_polyTime.comp firstWord_polyTime)
  have p2 : PolyTime cS := secondWord_polyTime.comp (firstWord_polyTime.comp firstWord_polyTime)
  have p3 : PolyTime cC := firstWord_polyTime.comp (secondWord_polyTime.comp firstWord_polyTime)
  have p4 : PolyTime cBits :=
    firstWord_polyTime.comp (secondWord_polyTime.comp (secondWord_polyTime.comp firstWord_polyTime))
  have p5 : PolyTime cP := firstWord_polyTime.comp (secondWord_polyTime.comp
    (secondWord_polyTime.comp (secondWord_polyTime.comp firstWord_polyTime)))
  have p6 : PolyTime cA := secondWord_polyTime.comp (secondWord_polyTime.comp
    (secondWord_polyTime.comp (secondWord_polyTime.comp firstWord_polyTime)))
  have hZ : PolyTime ZB := differenceOf_polyTime _ _ p2 (polyTime_comp (g:=sumW) sumW_polyTime
    (polyTime_comp (g:=dropWord) dropWord_polyTime (pairWith_polyTime _ _ p3
      (catF_polyTime _ _ secondWord_polyTime (constWord_polyTime [true])
        |> polyTime_congr (fun b => by simp [catF_spec,constWord])))))
  have hH : PolyTime HwB := encW_polyTime _ _
    (mulP_polyTime _ _ (differenceOf_polyTime _ _ p1 (polyTime_comp (g:=lenW) lenW_polyTime secondWord_polyTime)) hZ)
    (mulP_polyTime _ _ (pow2P_polyTime _ p4) p5)
  have hE : PolyTime elemC := pairWith_polyTime _ _ (firstWord_polyTime.comp
    (polyTime_comp (g:=nthWord) nthWord_polyTime (pairWith_polyTime _ _ p6 secondWord_polyTime))) hH
  exact polyTime_comp (g:=mapWith elemC) (mapWith_polyTime _ hE) (pairWith_polyTime _ _ hctx jList_polyTime)

/-- **The registered source gradients** (`referenceGradients (rootY,0) samples`). -/
def sourceGradW : Word → Word :=
  fun a => gradW (pairWords (pairWords (ratWord rootY) (ratWord 0)) (samplesW a))

theorem sourceGradW_polyTime : PolyTime sourceGradW :=
  polyTime_comp (g:=gradW) gradW_polyTime (pairWith_polyTime _ _ (constWord_polyTime _) samplesW_polyTime)

end ConvexUnfolding.SectionI.Reg3
