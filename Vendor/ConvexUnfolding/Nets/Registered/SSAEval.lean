module

public import ConvexUnfolding.Nets.Registered.CoreAssembly

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Budgeted registered SSA evaluator of circuit-body words (generic part)

Module `ConvexUnfolding.Nets.Registered.SSAEval`, namespace `ConvexUnfolding.SectionI.Reg4`.

The input format is that of REG's `PointsValSpec'` / `RecordsValSpec'` (module
`ConvexUnfolding.Nets.Registered.CoreAssembly2`): `pairWords B (pairWords cw (pairWords sw L))`, where `B` is a budget word,
`cw = pairWords prog (encodeList facetWords)` is a circuit-body word (`Reg.CircuitsRep`), `sw`
represents `s`, and `L` is an encoded list (point words or label words).

The SSA registers are evaluated **on the registers** (sharing kept, no `Expr` tree unfolded) at
`u = s*s`, every register value **normalized**
so that the stored word of a register is the canonical word `ratWord q` of its exact value `q`
(total semantics, `1/0 = 0`, as `SectionC.PointwiseEvaluation.value`). The register loop runs
under REG's `budgetedW` with the budget word `quadW` of length `(|in|+1)(4|in|+13)`.

Proved (all `PolyTime` are the unchanged `Complexity.PolyTime`, on **every** input word):

* `natBits_of_canonical`, `normW_ratWord : Represents x q → normW x = ratWord q`;
* `lookW_spec` (binary register index, clamped to unary), `snocW_spec`, `zipW_spec`;
* `stepW_instr`: one SSA instruction, exactly as `CircuitProgram.instruction`;
* `iter_stepW`: the whole trajectory, exactly as `CircuitProgram.run` (no size hypothesis);
* `quadW_length`, `quadW_polyTime`, `regsW_polyTime`;
* **`regsW_spec`**: if every register value has a canonical word of length `≤ 2|B|+4`, the
  register list is `encodeList (nodes.map (valOf (s*s)))`;
* `pointsValW`, `pointsValW_polyTime`, `pointsValW_eval`;
* `recordsValW sortLabelW`, `recordsValW_polyTime`, `recordsValW_eval` (REG2's `sortLabelW` is a
  parameter with `SortLabelWSpec`).

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg4

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionI.Reg
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.SignedRationalNormalization (encode signedValue)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList nthWord nthWord_spec nthWord_polyTime
  nonemptyWord nonemptyWord_spec nonemptyWord_polyTime encodeList_length foldWord foldWord_spec
  foldWord_polyTime)
open ConvexUnfolding.SectionF.SignedRationalField (ratNeg ratAdd ratMul ratNeg_polyTime ratAdd_polyTime
  ratMul_polyTime)
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents RepresentsPoint)
open ConvexUnfolding.SectionC.CircuitProgram (Instruction Node)
open ConvexUnfolding.SectionE.RegisteredWordViews (headWord headWord_spec headWord_polyTime tailWord
  tailWord_polyTime)

/-! ## Canonical words and normalization -/

theorem canonical_tail {b : Bool} {r : W} (h : Canonical (b::r)) : Canonical r ∧ (r=[] → b=true) := by
  rcases h with h|⟨bs,hbs⟩
  · simp at h
  · cases bs with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at hbs
      exact ⟨Or.inl hbs.2,fun _ => hbs.1⟩
    | cons c cs =>
      simp only [List.cons_append,List.cons.injEq] at hbs
      refine ⟨Or.inr ⟨cs,hbs.2⟩,fun h => ?_⟩
      rw [h] at hbs; simp at hbs

theorem canonical_pos {r : W} (h : Canonical r) (hne : r≠[]) : 0<value r := by
  rcases h with h|⟨bs,rfl⟩
  · exact absurd h hne
  · have := value_append_true_pos bs; omega

theorem natBits_zero : natBits 0=[] := by
  unfold natBits; simp

theorem natBits_of_canonical : ∀(w : W), Canonical w → natBits (value w)=w
  | [], _ => natBits_zero
  | b::r, h => by
    obtain ⟨hr,hb⟩ := canonical_tail h
    have ih := natBits_of_canonical r hr
    have hv : value (b::r)=bit b+2*value r := rfl
    have hne : value (b::r)≠0 := by
      rw [hv]
      cases b with
      | true => simp [bit]
      | false =>
        have hrne : r≠[] := fun e => by simpa using hb e
        have := canonical_pos hr hrne
        omega
    unfold natBits
    simp only [hne,↓reduceDIte]
    rw [hv]
    have h1 : (bit b+2*value r)/2=value r := by cases b <;> simp [bit] <;> omega
    have h2 : decide ((bit b+2*value r)%2=1)=b := by cases b <;> simp [bit] <;> omega
    rw [h1,h2,ih]

/-- Registered normalization of a rational word. -/
def normW : W → W := SectionE.SignedRationalNormalization.normalizeWord

theorem normW_polyTime : PolyTime normW := SectionE.SignedRationalNormalization.normalizeWord_polyTime

/-- **Normalization gives the canonical word** `ratWord q` of the represented rational. -/
theorem normW_ratWord {x : W} {q : Rat} (h : Represents x q) : normW x=ratWord q := by
  obtain ⟨s,n,d,rfl,hd,rfl⟩ := h
  obtain ⟨hcn,hcd,hdpos,hcop,hz⟩ := SectionE.SignedRationalNormalization.normalized_fields s n d hd
  have hval := SectionE.SignedRationalNormalization.normalized_value s n d hd
  have hrc := ratCode_signedValue _ _ _ hdpos hcop hz
  rw [hval] at hrc
  unfold normW ratWord
  rw [SectionE.SignedRationalNormalization.normalizeWord_encoded]
  generalize signedValue s n d=q at hrc ⊢
  simp only [Interface.ratCode,BinaryTarget.RationalCode.mk.injEq] at hrc
  obtain ⟨h1,h2,h3⟩ := hrc
  have h3' : q.den=value (quotient d (gcdWords n d)) := by
    have := q.den_pos; omega
  rw [h1,h2,h3',natBits_of_canonical _ hcn,natBits_of_canonical _ hcd]

theorem ratWord_length (q : Rat) :
    (ratWord q).length=2*(natBits q.num.natAbs).length+(natBits q.den).length+4 := by
  simp only [ratWord,encode,Complexity.pairWords_length,List.length_cons,List.length_nil]
  omega

/-! ## Lists -/

theorem listRel_length {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : ListRel R as bs) : as.length=bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem listRel_map {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} (g : α → γ) (k : β → δ)
    {as : List α} {bs : List β} (h : ListRel R as bs) (hgk : ∀a b, R a b → S (g a) (k b)) :
    ListRel S (as.map g) (bs.map k) := by
  induction h with
  | nil => exact ListRel.nil
  | cons hab _ ih => exact ListRel.cons (hgk _ _ hab) ih

theorem listRel_zip {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} :
    ∀{as : List α} {bs : List β} {cs : List γ} {ds : List δ}, ListRel R as bs → ListRel S cs ds →
      ListRel (fun x y => R x.1 y.1 ∧ S x.2 y.2) (as.zip cs) (bs.zip ds)
  | _, _, _, _, ListRel.nil, _ => by simpa using ListRel.nil
  | _, _, _, _, ListRel.cons _ _, ListRel.nil => by simpa using ListRel.nil
  | _, _, _, _, ListRel.cons hab hr, ListRel.cons hcd hs =>
    ListRel.cons ⟨hab,hcd⟩ (listRel_zip hr hs)

theorem encodeList_cons_length (x : W) (xs : List W) :
    (encodeList (x::xs)).length=2*x.length+1+(encodeList xs).length :=
  Complexity.pairWords_length x (encodeList xs)

theorem encodeList_drop_le : ∀(xs : List W) (j : Nat), (encodeList (xs.drop j)).length≤(encodeList xs).length
  | [], j => by simp
  | x::xs, 0 => by simp
  | x::xs, j+1 => by
    rw [List.drop_succ_cons,encodeList_cons_length]
    have := encodeList_drop_le xs j
    omega

theorem encodeList_le_of_bound (M : Nat) : ∀(vs : List W), (∀v, v∈vs → v.length≤M) →
    (encodeList vs).length≤vs.length*(2*M+1)
  | [], _ => by simp [encodeList]
  | v::vs, h => by
    rw [encodeList_cons_length,List.length_cons,Nat.add_mul,Nat.one_mul]
    have h1 := h v (by simp)
    have h2 := encodeList_le_of_bound M vs (fun w hw => h w (by simp [hw]))
    omega

/-! ## Register lookup, append -/

/-- `lookW (pairWords (encodeList xs) iw) = xs[value iw]` (binary index, clamped to unary). -/
def lookW (w : W) : W :=
  nthWord (pairWords (firstWord w) (unaryClampW (pairWords (secondWord w) (firstWord w))))

theorem lookW_polyTime : PolyTime lookW :=
  polyTime_comp (g:=nthWord) nthWord_polyTime (pairWith_polyTime _ _ firstWord_polyTime
    (polyTime_comp (g:=unaryClampW) unaryClampW_polyTime
      (pairWith_polyTime _ _ secondWord_polyTime firstWord_polyTime)))

theorem lookW_spec (xs : List W) (iw y : W) (h : xs[value iw]?=some y) :
    lookW (pairWords (encodeList xs) iw)=y := by
  have hlt : value iw<xs.length := by
    rcases Nat.lt_or_ge (value iw) xs.length with h'|h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at h; cases h
  have hle := encodeList_length xs
  simp only [lookW,firstWord_pair,secondWord_pair,unaryClampW_spec,nthWord_spec,List.length_replicate]
  rw [Nat.min_eq_left (by omega)]
  simp [List.getD_eq_getElem?_getD,h]

/-- `snocW (pairWords (encodeList xs) y) = encodeList (xs ++ [y])`. -/
def snocW (w : W) : W := revListW (pairWords (secondWord w) (revListW (firstWord w)))

theorem snocW_polyTime : PolyTime snocW :=
  polyTime_comp (g:=revListW) revListW_polyTime (pairWith_polyTime _ _ secondWord_polyTime
    (polyTime_comp (g:=revListW) revListW_polyTime firstWord_polyTime))

theorem snocW_spec (xs : List W) (y : W) : snocW (pairWords (encodeList xs) y)=encodeList (xs++[y]) := by
  simp only [snocW,firstWord_pair,secondWord_pair,revListW_spec]
  rw [show pairWords y (encodeList xs.reverse)=encodeList (y::xs.reverse) from rfl,revListW_spec]
  simp

/-! ## Bits of a binary tag -/

theorem headD_eq_decide (w : W) : w.headD false=decide (value w%2=1) := by
  cases w with
  | nil => simp [value]
  | cons b r =>
    show b=decide ((bit b+2*value r)%2=1)
    cases b <;> simp [bit] <;> omega

theorem value_tail (w : W) : value w.tail=value w/2 := by
  cases w with
  | nil => simp [value]
  | cons b r =>
    show value r=(bit b+2*value r)/2
    cases b <;> simp [bit] <;> omega

/-! ## The SSA step

A state is `pairWords sw (pairWords rest vals)`: the squeeze word, the encoded list of the
remaining instruction words, and the encoded list of the register values computed so far. -/

def restOf (a : W) : W := firstWord (secondWord a)
def valsOf (a : W) : W := secondWord (secondWord a)
def insOf (a : W) : W := firstWord (restOf a)
def tagOf (a : W) : W := firstWord (insOf a)
def opsOf (a : W) : W := secondWord (insOf a)
/-- The register whose binary index is `f a`. -/
def argW (f : W → W) (a : W) : W := lookW (pairWords (valsOf a) (f a))
def constR (a : W) : W := opsOf a
def paramR (a : W) : W := squareW (firstWord a)
def negR (a : W) : W := ratNeg (argW opsOf a)
def addR (a : W) : W :=
  ratAdd (pairWords (argW (fun a => firstWord (opsOf a)) a) (argW (fun a => secondWord (opsOf a)) a))
def mulR (a : W) : W :=
  ratMul (pairWords (argW (fun a => firstWord (opsOf a)) a) (argW (fun a => secondWord (opsOf a)) a))
def invR (a : W) : W := ratInvTotalW (argW opsOf a)
def bit0W (a : W) : W := headWord (tagOf a)
def bit1W (a : W) : W := headWord (tailWord (tagOf a))
def bit2W (a : W) : W := headWord (tailWord (tailWord (tagOf a)))
/-- Unnormalized value of the next instruction (dispatch on the three low tag bits). -/
def rawW : W → W :=
  condWord bit2W (condWord bit0W invR mulR)
    (condWord bit1W (condWord bit0W addR negR) (condWord bit0W paramR constR))
def newW (a : W) : W := normW (rawW a)
def buildW (a : W) : W :=
  pairWords (firstWord a) (pairWords (secondWord (restOf a)) (snocW (pairWords (valsOf a) (newW a))))
/-- **One SSA round** (identity once the program is exhausted). -/
def stepW : W → W := condWord (fun a => nonemptyWord (restOf a)) buildW (fun a => a)

theorem restOf_polyTime : PolyTime restOf := polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime
theorem valsOf_polyTime : PolyTime valsOf := polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime
theorem insOf_polyTime : PolyTime insOf := polyTime_comp (g:=firstWord) firstWord_polyTime restOf_polyTime
theorem tagOf_polyTime : PolyTime tagOf := polyTime_comp (g:=firstWord) firstWord_polyTime insOf_polyTime
theorem opsOf_polyTime : PolyTime opsOf := polyTime_comp (g:=secondWord) secondWord_polyTime insOf_polyTime

theorem argW_polyTime (f : W → W) (hf : PolyTime f) : PolyTime (argW f) :=
  polyTime_comp (g:=lookW) lookW_polyTime (pairWith_polyTime _ _ valsOf_polyTime hf)

theorem stepW_polyTime : PolyTime stepW := by
  have h1 : PolyTime (fun a => firstWord (opsOf a)) := polyTime_comp (g:=firstWord) firstWord_polyTime opsOf_polyTime
  have h2 : PolyTime (fun a => secondWord (opsOf a)) := polyTime_comp (g:=secondWord) secondWord_polyTime opsOf_polyTime
  have hc : PolyTime constR := opsOf_polyTime
  have hp : PolyTime paramR := polyTime_comp (g:=squareW) squareW_polyTime firstWord_polyTime
  have hn : PolyTime negR := polyTime_comp (g:=ratNeg) ratNeg_polyTime (argW_polyTime _ opsOf_polyTime)
  have ha : PolyTime addR :=
    polyTime_comp (g:=ratAdd) ratAdd_polyTime (pairWith_polyTime _ _ (argW_polyTime _ h1) (argW_polyTime _ h2))
  have hm : PolyTime mulR :=
    polyTime_comp (g:=ratMul) ratMul_polyTime (pairWith_polyTime _ _ (argW_polyTime _ h1) (argW_polyTime _ h2))
  have hi : PolyTime invR :=
    polyTime_comp (g:=ratInvTotalW) ratInvTotalW_polyTime (argW_polyTime _ opsOf_polyTime)
  have hb0 : PolyTime bit0W := polyTime_comp (g:=headWord) headWord_polyTime tagOf_polyTime
  have hb1 : PolyTime bit1W :=
    polyTime_comp (g:=headWord) headWord_polyTime (polyTime_comp (g:=tailWord) tailWord_polyTime tagOf_polyTime)
  have hb2 : PolyTime bit2W :=
    polyTime_comp (g:=headWord) headWord_polyTime (polyTime_comp (g:=tailWord) tailWord_polyTime
      (polyTime_comp (g:=tailWord) tailWord_polyTime tagOf_polyTime))
  have hr : PolyTime rawW :=
    condWord_polyTime _ _ _ hb2 (condWord_polyTime _ _ _ hb0 hi hm)
      (condWord_polyTime _ _ _ hb1 (condWord_polyTime _ _ _ hb0 ha hn) (condWord_polyTime _ _ _ hb0 hp hc))
  have hnew : PolyTime newW := polyTime_comp (g:=normW) normW_polyTime hr
  have hb : PolyTime buildW :=
    pairWith_polyTime _ _ firstWord_polyTime (pairWith_polyTime _ _
      (polyTime_comp (g:=secondWord) secondWord_polyTime restOf_polyTime)
      (polyTime_comp (g:=snocW) snocW_polyTime (pairWith_polyTime _ _ valsOf_polyTime hnew)))
  exact condWord_polyTime _ _ _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime restOf_polyTime) hb
    polyTime_id

/-- Dispatch on a binary tag `natBits k`. -/
theorem rawW_tag (k : Nat) (a : W) (htag : tagOf a=natBits k) :
    rawW a=if k/2/2%2=1 then (if k%2=1 then invR a else mulR a)
      else (if k/2%2=1 then (if k%2=1 then addR a else negR a) else (if k%2=1 then paramR a else constR a)) := by
  simp only [rawW,condWord_spec,bit0W,bit1W,bit2W,headWord_spec,List.headD_cons,headD_eq_decide,
    tailWord,value_tail,htag,natBits_value,decide_eq_true_eq]

/-! ## Exact meaning of one round -/

/-- Canonical word of the value of a node at `u`. -/
def valOf (u : Rat) (n : Node) : W := ratWord (SectionC.PointwiseEvaluation.value u n.expression)

/-- The state with squeeze word `sw`, remaining instruction words `ws`, register words `vs`. -/
def stateW (sw : W) (ws vs : List W) : W := pairWords sw (pairWords (encodeList ws) (encodeList vs))

theorem stateW_length (sw : W) (ws vs : List W) :
    (stateW sw ws vs).length=2*sw.length+1+(2*(encodeList ws).length+1+(encodeList vs).length) := by
  simp [stateW]

theorem stepW_done (sw : W) (vs : List W) : stepW (stateW sw [] vs)=stateW sw [] vs := by
  simp [stepW,condWord_spec,restOf,stateW,nonemptyWord_spec,encodeList]

theorem iter_stepW_done (sw : W) (vs : List W) : ∀j, iter stepW j (stateW sw [] vs)=stateW sw [] vs := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [iter_succ,stepW_done,ih]

theorem lookW_env {u : Rat} {env : List Node} {iw : W} {na : Node} (h : env[value iw]?=some na) :
    lookW (pairWords (encodeList (env.map (valOf u))) iw)=valOf u na :=
  lookW_spec _ _ _ (by rw [List.getElem?_map,h]; rfl)

theorem valOf_represents (u : Rat) (n : Node) :
    Represents (valOf u n) (SectionC.PointwiseEvaluation.value u n.expression) := ratWord_represents _

/-- The unnormalized round value represents the exact value of the new node. -/
theorem rawW_represents {sw : W} {s : Rat} (hs : Represents sw s) (w : W) (i : Instruction)
    (hi : InstrRep w i) (env : List Node) (n : Node)
    (hn : SectionC.CircuitProgram.instruction env i=some n) (ws : List W) :
    Represents (rawW (stateW sw (w::ws) (env.map (valOf (s*s)))))
      (SectionC.PointwiseEvaluation.value (s*s) n.expression) := by
  generalize ha : stateW sw (w::ws) (env.map (valOf (s*s)))=a
  have hfa : firstWord a=sw := by rw [← ha]; simp [stateW]
  have hins : insOf a=w := by rw [← ha]; simp [stateW,insOf,restOf,encodeList]
  have hvals : valsOf a=encodeList (env.map (valOf (s*s))) := by rw [← ha]; simp [stateW,valsOf]
  cases i with
  | constant q =>
    obtain ⟨r,rfl,hr⟩ := hi
    cases Option.some.inj hn
    have e : rawW a=constR a := by rw [rawW_tag 0 a (by simp [tagOf,hins])]; simp
    rw [e]
    exact (show Represents (constR a) q by simpa [constR,opsOf,hins] using hr)
  | parameter =>
    have hw : w=pairWords (natBits 1) [] := hi
    cases Option.some.inj hn
    have e : rawW a=paramR a := by rw [rawW_tag 1 a (by simp [tagOf,hins,hw])]; simp
    rw [e]
    exact (show Represents (paramR a) (s*s) by simpa [paramR,hfa] using squareW_represents hs)
  | negate j =>
    obtain ⟨aw,rfl,hav⟩ := hi
    unfold SectionC.CircuitProgram.instruction at hn
    obtain ⟨na,hna,h⟩ := Option.bind_eq_some_iff.mp hn
    cases Option.some.inj h
    have e : rawW a=negR a := by rw [rawW_tag 2 a (by simp [tagOf,hins])]; simp
    have hl : argW opsOf a=valOf (s*s) na := by
      simp only [argW,opsOf,hins,secondWord_pair,hvals]; exact lookW_env (by rw [hav]; exact hna)
    rw [e,negR,hl]
    exact represents_neg (valOf_represents (s*s) na)
  | add j k =>
    obtain ⟨aw,bw,rfl,hav,hbv⟩ := hi
    unfold SectionC.CircuitProgram.instruction at hn
    obtain ⟨na,hna,h⟩ := Option.bind_eq_some_iff.mp hn
    obtain ⟨nb,hnb,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    have e : rawW a=addR a := by rw [rawW_tag 3 a (by simp [tagOf,hins])]; simp
    have hl1 : argW (fun a => firstWord (opsOf a)) a=valOf (s*s) na := by
      simp only [argW,opsOf,hins,secondWord_pair,firstWord_pair,hvals]
      exact lookW_env (by rw [hav]; exact hna)
    have hl2 : argW (fun a => secondWord (opsOf a)) a=valOf (s*s) nb := by
      simp only [argW,opsOf,hins,secondWord_pair,hvals]
      exact lookW_env (by rw [hbv]; exact hnb)
    rw [e,addR,hl1,hl2]
    exact Represents.add (valOf_represents (s*s) na) (valOf_represents (s*s) nb)
  | multiply j k =>
    obtain ⟨aw,bw,rfl,hav,hbv⟩ := hi
    unfold SectionC.CircuitProgram.instruction at hn
    obtain ⟨na,hna,h⟩ := Option.bind_eq_some_iff.mp hn
    obtain ⟨nb,hnb,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    have e : rawW a=mulR a := by rw [rawW_tag 4 a (by simp [tagOf,hins])]; simp
    have hl1 : argW (fun a => firstWord (opsOf a)) a=valOf (s*s) na := by
      simp only [argW,opsOf,hins,secondWord_pair,firstWord_pair,hvals]
      exact lookW_env (by rw [hav]; exact hna)
    have hl2 : argW (fun a => secondWord (opsOf a)) a=valOf (s*s) nb := by
      simp only [argW,opsOf,hins,secondWord_pair,hvals]
      exact lookW_env (by rw [hbv]; exact hnb)
    rw [e,mulR,hl1,hl2]
    exact Represents.mul (valOf_represents (s*s) na) (valOf_represents (s*s) nb)
  | inverse j =>
    obtain ⟨aw,rfl,hav⟩ := hi
    unfold SectionC.CircuitProgram.instruction at hn
    obtain ⟨na,hna,h⟩ := Option.bind_eq_some_iff.mp hn
    split at h
    · cases h
    · cases Option.some.inj h
      have e : rawW a=invR a := by rw [rawW_tag 5 a (by simp [tagOf,hins])]; simp
      have hl : argW opsOf a=valOf (s*s) na := by
        simp only [argW,opsOf,hins,secondWord_pair,hvals]; exact lookW_env (by rw [hav]; exact hna)
      rw [e,invR,hl]
      exact represents_invTotal (valOf_represents (s*s) na)

/-- **One round is one SSA instruction** (exact, no size hypothesis). -/
theorem stepW_instr {sw : W} {s : Rat} (hs : Represents sw s) (w : W) (i : Instruction)
    (hi : InstrRep w i) (env : List Node) (n : Node)
    (hn : SectionC.CircuitProgram.instruction env i=some n) (ws : List W) :
    stepW (stateW sw (w::ws) (env.map (valOf (s*s))))=stateW sw ws ((env++[n]).map (valOf (s*s))) := by
  have hr := normW_ratWord (rawW_represents hs w i hi env n hn ws)
  have hne : stateW sw (w::ws) (env.map (valOf (s*s)))=
      pairWords sw (pairWords (pairWords w (encodeList ws)) (encodeList (env.map (valOf (s*s))))) := rfl
  have hnew : newW (stateW sw (w::ws) (env.map (valOf (s*s))))=valOf (s*s) n := hr
  rw [stepW,condWord_spec]
  rw [show (nonemptyWord (restOf (stateW sw (w::ws) (env.map (valOf (s*s)))))).headD false=true by
    simp [hne,restOf,nonemptyWord_spec,SectionF.RegisteredListFold.pairWords_ne_nil]]
  simp only [ite_true,buildW,hnew]
  rw [hne]
  simp only [restOf,valsOf,firstWord_pair,secondWord_pair,snocW_spec,List.map_append,List.map_cons,
    List.map_nil,stateW]

theorem run_prefix : ∀(p : List Instruction) (env out : List Node),
    SectionC.CircuitProgram.run env p=some out → ∃new, out=env++new ∧ new.length=p.length
  | [], env, out, h => by
    simp only [SectionC.CircuitProgram.run,Option.some.injEq] at h
    exact ⟨[],by simp [h],rfl⟩
  | i::is, env, out, h => by
    unfold SectionC.CircuitProgram.run at h
    obtain ⟨n,_,hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨new,rfl,hl⟩ := run_prefix is (env++[n]) out hr
    exact ⟨n::new,by simp,by simp [hl]⟩

/-- **The trajectory of the round function is the run of the SSA program** (no size hypothesis). -/
theorem iter_stepW {sw : W} {s : Rat} (hs : Represents sw s) : ∀(p : List Instruction) (ws : List W)
    (env out : List Node), ListRel InstrRep ws p → SectionC.CircuitProgram.run env p=some out →
    ∀j, iter stepW j (stateW sw ws (env.map (valOf (s*s))))=
      stateW sw (ws.drop j) ((out.take (env.length+j)).map (valOf (s*s)))
  | [], ws, env, out, hrel, hrun, j => by
    cases hrel
    simp only [SectionC.CircuitProgram.run,Option.some.injEq] at hrun
    subst hrun
    rw [iter_stepW_done,List.drop_nil,List.take_of_length_le (by omega)]
  | i::is, ws, env, out, hrel, hrun, j => by
    cases hrel with
    | cons hi hrel' =>
      rename_i w ws'
      have hrun' := hrun
      unfold SectionC.CircuitProgram.run at hrun'
      obtain ⟨n,hn,hr⟩ := Option.bind_eq_some_iff.mp hrun'
      cases j with
      | zero =>
        obtain ⟨new,rfl,_⟩ := run_prefix _ _ _ hrun
        simp
      | succ j =>
        rw [iter_succ,stepW_instr hs w i hi env n hn ws',iter_stepW hs is ws' (env++[n]) out hrel' hr j]
        simp only [List.drop_succ_cons,List.length_append,List.length_cons,List.length_nil]
        rw [show env.length+1+j=env.length+(j+1) by omega]

/-! ## The budget word -/

/-- One round of the quadratic budget: append the second field to the first. -/
def qStep : W → W := pairWith (fun a => appendWord (pairWith firstWord secondWord a)) secondWord

theorem qStep_polyTime : PolyTime qStep :=
  pairWith_polyTime _ _ (polyTime_comp (g:=appendWord) appendWord_polyTime
    (pairWith_polyTime _ _ firstWord_polyTime secondWord_polyTime)) secondWord_polyTime

theorem qStep_eq (a : W) : qStep a=pairWords (firstWord a++secondWord a) (secondWord a) := by
  simp [qStep,pairWith]

theorem iter_qStep_second (a : W) : ∀i, secondWord (iter qStep i a)=secondWord a := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih => rw [iter_succ_outer,qStep_eq,secondWord_pair,ih]

theorem iter_qStep_length (a : W) : ∀i, (iter qStep i a).length≤a.length+i*(2*a.length+1) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iter_succ_outer,qStep_eq]
    have hs := iter_qStep_second a i
    have hp := pairShape (iter qStep i a)
    have hpa := pairShape a
    rw [hs] at hp ⊢
    simp only [Complexity.pairWords_length,List.length_append,Nat.add_mul,Nat.one_mul]
    omega

theorem iter_qStep_pair (X Y : W) : ∀i, ∃Z : W, iter qStep i (pairWords X Y)=pairWords Z Y ∧
    Z.length=X.length+i*Y.length := by
  intro i
  induction i with
  | zero => exact ⟨X,rfl,by simp⟩
  | succ i ih =>
    obtain ⟨Z,hZ,hl⟩ := ih
    refine ⟨Z++Y,?_,?_⟩
    · rw [iter_succ_outer,hZ,qStep_eq,firstWord_pair,secondWord_pair]
    · simp [hl,Nat.add_mul]; omega

/-- A word of length `(|w|+1)(4|w|+13)`. -/
def quadW (w : W) : W :=
  firstWord (iterateWith qStep (pairWith (constWord []) (budgetW 4 13)) (budgetW 1 1) w)

theorem quadW_length (w : W) : (quadW w).length=(w.length+1)*(4*w.length+13) := by
  obtain ⟨Z,hZ,hl⟩ := iter_qStep_pair [] (List.replicate (4*w.length+13) true) (1*w.length+1)
  simp only [quadW,iterateWith,pairWith,constWord,budgetW_spec,List.length_replicate,hZ,firstWord_pair,hl,
    List.length_nil]
  rw [Nat.one_mul,Nat.zero_add]

theorem quadW_polyTime : PolyTime quadW := by
  refine polyTime_comp (g:=firstWord) firstWord_polyTime (iterateWith_polyTime _ _ _ ?_
    (pairWith_polyTime _ _ (constWord_polyTime []) (budgetW_polyTime 4 13)) (budgetW_polyTime 1 1))
  apply iterateWord_polyTime qStep qStep_polyTime (fun L => L+L*(2*L+1))
    (PolynomialBound.identity.add (PolynomialBound.identity.mul
      (((PolynomialBound.constant 2).mul PolynomialBound.identity).add (PolynomialBound.constant 1))))
  intro L a b hlen i hi
  have h1 := iter_qStep_length a i
  have h2 : i*(2*a.length+1)≤L*(2*L+1) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-! ## The register evaluator -/

def cwOf (w : W) : W := firstWord (secondWord w)
def swOf (w : W) : W := firstWord (secondWord (secondWord w))
def listOf (w : W) : W := secondWord (secondWord (secondWord w))
def progOf (w : W) : W := firstWord (cwOf w)
def initW (w : W) : W := pairWords (swOf w) (pairWords (progOf w) [])

/-- **Budgeted SSA evaluation of all registers**: input `pairWords B (pairWords cw (pairWords sw L))`,
output the encoded list of the normalized register values at `u = s*s`. -/
def regsW (w : W) : W := valsOf (budgetedW stepW (pairWords (pairWords (quadW w) (initW w)) (progOf w)))

theorem cwOf_polyTime : PolyTime cwOf := polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime
theorem swOf_polyTime : PolyTime swOf :=
  polyTime_comp (g:=firstWord) firstWord_polyTime (polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime)
theorem listOf_polyTime : PolyTime listOf :=
  polyTime_comp (g:=secondWord) secondWord_polyTime (polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime)
theorem progOf_polyTime : PolyTime progOf := polyTime_comp (g:=firstWord) firstWord_polyTime cwOf_polyTime

theorem regsW_polyTime : PolyTime regsW :=
  polyTime_comp (g:=valsOf) valsOf_polyTime (polyTime_comp (g:=budgetedW stepW) (budgetedW_polyTime _ stepW_polyTime)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ quadW_polyTime
      (pairWith_polyTime _ _ swOf_polyTime (pairWith_polyTime _ _ progOf_polyTime (constWord_polyTime []))))
      progOf_polyTime))

theorem run_length {p : List Instruction} {nodes : List Node} (h : SectionC.CircuitProgram.run [] p=some nodes) :
    nodes.length=p.length := by
  obtain ⟨new,rfl,hl⟩ := run_prefix p [] nodes h
  simpa using hl

/-- **Meaning of the register evaluator**: whenever every register value has a canonical word of
length at most `2|B|+4`, the output is the list of canonical words of the exact register values. -/
theorem regsW_spec (B cw sw L : W) (nodes : List Node) (fs : List SectionC.LiteralStellarBirth.EFacet)
    (s : Rat) (hc : CircuitsRep cw nodes fs) (hs : Represents sw s)
    (hfit : ∀n, n∈nodes → (valOf (s*s) n).length≤2*B.length+4) :
    regsW (pairWords B (pairWords cw (pairWords sw L)))=encodeList (nodes.map (valOf (s*s))) := by
  obtain ⟨p,pw,fws,rfl,⟨ws,rfl,hrel⟩,hrun,_⟩ := hc
  generalize hin : pairWords B (pairWords (pairWords (encodeList ws) (encodeList fws)) (pairWords sw L))=inp
  have hprog : progOf inp=encodeList ws := by rw [← hin]; simp [progOf,cwOf]
  have hinit : initW inp=stateW sw ws (([] : List Node).map (valOf (s*s))) := by
    rw [← hin]; simp [initW,swOf,progOf,cwOf,stateW,encodeList]
  have htraj := iter_stepW hs p ws [] nodes hrel hrun
  have hlen := listRel_length hrel
  have hnl := run_length hrun
  have hwl := encodeList_length ws
  -- sizes
  have hinl : 2*B.length+2*(2*(encodeList ws).length+1+(encodeList fws).length)+2*sw.length+3≤inp.length := by
    rw [← hin]; simp only [Complexity.pairWords_length]; omega
  have hbud : ∀j, j<(encodeList ws).length →
      (stepW (iter stepW j (initW inp))).length≤(quadW inp).length := by
    intro j _
    rw [hinit,← iter_succ_outer stepW j,htraj,stateW_length,quadW_length]
    simp only [List.length_nil,Nat.zero_add]
    have hd := encodeList_drop_le ws (j+1)
    have hv := encodeList_le_of_bound (2*B.length+4) ((nodes.take (j+1)).map (valOf (s*s))) (by
      intro v hv
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hv
      exact hfit n (List.mem_of_mem_take hn))
    have ht : ((nodes.take (j+1)).map (valOf (s*s))).length≤(encodeList ws).length := by
      simp only [List.length_map,List.length_take]; omega
    have hm : ((nodes.take (j+1)).map (valOf (s*s))).length*(2*(2*B.length+4)+1)≤
        inp.length*(4*inp.length+9) := Nat.mul_le_mul (by omega) (by omega)
    generalize ((nodes.take (j+1)).map (valOf (s*s))).length*(2*(2*B.length+4)+1)=X at hv hm
    have hq : (inp.length+1)*(4*inp.length+13)=inp.length*(4*inp.length+9)+(8*inp.length+13) := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul]; omega
    rw [hq]
    omega
  simp only [regsW,hprog]
  rw [budgetedW_spec _ _ _ _ hbud,hinit,htraj,List.drop_of_length_le (by omega),
    List.take_of_length_le (by omega)]
  simp [valsOf,stateW]

/-! ## Points at the squeeze -/

/-- In a map context `pairWords (pairWords sw regs) item`: the register with index `f item`. -/
def lkW (f : W → W) (c : W) : W := lookW (pairWords (secondWord (firstWord c)) (f (secondWord c)))

theorem lkW_polyTime (f : W → W) (hf : PolyTime f) : PolyTime (lkW f) :=
  polyTime_comp (g:=lookW) lookW_polyTime (pairWith_polyTime _ _
    (polyTime_comp (g:=secondWord) secondWord_polyTime firstWord_polyTime)
    (polyTime_comp (g:=f) hf secondWord_polyTime))

theorem lkW_spec {u : Rat} {nodes : List Node} {sw item : W} {f : W → W}
    {e : SectionC.DividedDifference.Expr} (h : IdxRep nodes (f item) e) :
    lkW f (pairWords (pairWords sw (encodeList (nodes.map (valOf u)))) item)=
      ratWord (SectionC.PointwiseEvaluation.value u e) := by
  obtain ⟨n,hn,rfl⟩ := h
  simp only [lkW,firstWord_pair,secondWord_pair]
  exact lookW_env hn

/-- One physical point from a point word of register indices. -/
def pointG : W → W :=
  pairWith (lkW firstWord) (pairWith (lkW (fun p => firstWord (secondWord p)))
    (fun c => ratMul (pairWords (firstWord (firstWord c)) (lkW (fun p => secondWord (secondWord p)) c))))

theorem pointG_polyTime : PolyTime pointG :=
  pairWith_polyTime _ _ (lkW_polyTime _ firstWord_polyTime) (pairWith_polyTime _ _
    (lkW_polyTime _ (polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime))
    (polyTime_comp (g:=ratMul) ratMul_polyTime (pairWith_polyTime _ _
      (polyTime_comp (g:=firstWord) firstWord_polyTime firstWord_polyTime)
      (lkW_polyTime _ (polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime)))))

theorem pointG_spec {sw : W} {s : Rat} (hs : Represents sw s) {nodes : List Node} {pw : W}
    {e : SectionC.ExprSafety.E3} (h : PointRep nodes pw e) :
    RepresentsPoint (pointG (pairWords (pairWords sw (encodeList (nodes.map (valOf (s*s))))) pw)) (physAt s e) := by
  obtain ⟨ix,iy,iz,rfl,hx,hy,hz⟩ := h
  have ex := lkW_spec (u:=s*s) (sw:=sw) (f:=firstWord) (item:=pairWords ix (pairWords iy iz))
    (by simpa using hx)
  have ey := lkW_spec (u:=s*s) (sw:=sw) (f:=fun p => firstWord (secondWord p))
    (item:=pairWords ix (pairWords iy iz)) (by simpa using hy)
  have ez := lkW_spec (u:=s*s) (sw:=sw) (f:=fun p => secondWord (secondWord p))
    (item:=pairWords ix (pairWords iy iz)) (by simpa using hz)
  refine ⟨?_,?_,?_⟩
  · simp only [pointG,pairWith,firstWord_pair]; rw [ex]; exact ratWord_represents _
  · simp only [pointG,pairWith,firstWord_pair,secondWord_pair]; rw [ey]; exact ratWord_represents _
  · simp only [pointG,pairWith,firstWord_pair,secondWord_pair]; rw [ez]
    exact Represents.mul hs (ratWord_represents _)

/-- **Registered points at the squeeze**: input `pairWords B (pairWords cw (pairWords sw (encodeList pws)))`. -/
def pointsValW (w : W) : W := mapWith pointG (pairWords (pairWords (swOf w) (regsW w)) (listOf w))

theorem pointsValW_polyTime : PolyTime pointsValW :=
  polyTime_comp (g:=mapWith pointG) (mapWith_polyTime _ pointG_polyTime)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ swOf_polyTime regsW_polyTime) listOf_polyTime)

theorem pointsValW_eval (B cw sw : W) (nodes : List Node) (fs : List SectionC.LiteralStellarBirth.EFacet)
    (s : Rat) (pws : List W) (es : List SectionC.ExprSafety.E3) (hc : CircuitsRep cw nodes fs)
    (hs : Represents sw s) (hfit : ∀n, n∈nodes → (valOf (s*s) n).length≤2*B.length+4)
    (hp : ListRel (PointRep nodes) pws es) :
    ∃vws, pointsValW (pairWords B (pairWords cw (pairWords sw (encodeList pws))))=encodeList vws ∧
      ListRel RepresentsPoint vws (es.map (physAt s)) := by
  refine ⟨pws.map (fun x => pointG (pairWords (pairWords sw (encodeList (nodes.map (valOf (s*s))))) x)),?_,?_⟩
  · simp only [pointsValW,swOf,listOf,firstWord_pair,secondWord_pair]
    rw [regsW_spec B cw sw _ nodes fs s hc hs hfit,mapWith_spec]
  · exact listRel_map _ _ hp (fun _ _ h => pointG_spec hs h)

/-! ## Zip of two encoded lists -/

def zipG : W → W :=
  condWord (fun w => nonemptyWord (firstWord (firstWord w)))
    (fun w => pairWords (secondWord (firstWord (firstWord w)))
      (pairWords (pairWords (secondWord w) (firstWord (firstWord (firstWord w)))) (secondWord (firstWord w))))
    firstWord

theorem zipG_polyTime : PolyTime zipG := by
  have hff : PolyTime (fun w => firstWord (firstWord w)) :=
    polyTime_comp (g:=firstWord) firstWord_polyTime firstWord_polyTime
  refine condWord_polyTime _ _ _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime hff) ?_ firstWord_polyTime
  exact pairWith_polyTime _ _ (polyTime_comp (g:=secondWord) secondWord_polyTime hff)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ secondWord_polyTime
      (polyTime_comp (g:=firstWord) firstWord_polyTime hff))
      (polyTime_comp (g:=secondWord) secondWord_polyTime firstWord_polyTime))

theorem zipG_grow (acc x : W) : (zipG (pairWords acc x)).length≤acc.length+4*x.length+4 := by
  have h1 := pairShape acc
  have h2 := pairShape (firstWord acc)
  simp only [zipG,condWord_spec,firstWord_pair,secondWord_pair]
  split
  · simp only [Complexity.pairWords_length]; omega
  · omega

def pairPr (p : W × W) : W := pairWords p.1 p.2

theorem zip_foldl : ∀(as bs out : List W),
    as.foldl (fun a x => zipG (pairWords a x)) (pairWords (encodeList bs) (encodeList out))=
      pairWords (encodeList (bs.drop as.length)) (encodeList (((as.zip bs).map pairPr).reverse++out))
  | [], bs, out => by simp
  | a::as, [], out => by
    have h : zipG (pairWords (pairWords (encodeList []) (encodeList out)) a)=
        pairWords (encodeList []) (encodeList out) := by
      simp [zipG,condWord_spec,nonemptyWord_spec,encodeList]
    rw [List.foldl_cons,h,zip_foldl as [] out]
    simp
  | a::as, b::bs, out => by
    have h : zipG (pairWords (pairWords (encodeList (b::bs)) (encodeList out)) a)=
        pairWords (encodeList bs) (encodeList (pairPr (a,b)::out)) := by
      simp [zipG,condWord_spec,nonemptyWord_spec,encodeList,SectionF.RegisteredListFold.pairWords_ne_nil,pairPr]
    rw [List.foldl_cons,h,zip_foldl as bs _]
    simp

/-- `zipW (pairWords (encodeList as) (encodeList bs)) = encodeList ((as.zip bs).map pairPr)`. -/
def zipW (w : W) : W :=
  revListW (secondWord (foldWord zipG (pairWords (pairWords (secondWord w) []) (firstWord w))))

theorem zipW_spec (as bs : List W) :
    zipW (pairWords (encodeList as) (encodeList bs))=encodeList ((as.zip bs).map pairPr) := by
  have h := zip_foldl as bs []
  simp only [encodeList,List.append_nil] at h
  simp only [zipW,firstWord_pair,secondWord_pair,foldWord_spec,h,revListW_spec,List.reverse_reverse]

theorem zipW_polyTime : PolyTime zipW :=
  polyTime_comp (g:=revListW) revListW_polyTime (polyTime_comp (g:=secondWord) secondWord_polyTime
    (polyTime_comp (g:=foldWord zipG) (foldWord_polyTime zipG zipG_polyTime 4 4 zipG_grow)
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ secondWord_polyTime (constWord_polyTime []))
        firstWord_polyTime)))

/-! ## Face records at the squeeze -/

def addF (f g : W → W) (c : W) : W := ratAdd (pairWords (f c) (g c))
def mulF (f g : W → W) (c : W) : W := ratMul (pairWords (f c) (g c))
def negF (f : W → W) (c : W) : W := ratNeg (f c)
def invF (f : W → W) (c : W) : W := ratInvTotalW (f c)
def subF (f g : W → W) : W → W := addF f (negF g)

theorem addF_polyTime {f g : W → W} (hf : PolyTime f) (hg : PolyTime g) : PolyTime (addF f g) :=
  polyTime_comp (g:=ratAdd) ratAdd_polyTime (pairWith_polyTime _ _ hf hg)
theorem mulF_polyTime {f g : W → W} (hf : PolyTime f) (hg : PolyTime g) : PolyTime (mulF f g) :=
  polyTime_comp (g:=ratMul) ratMul_polyTime (pairWith_polyTime _ _ hf hg)
theorem negF_polyTime {f : W → W} (hf : PolyTime f) : PolyTime (negF f) :=
  polyTime_comp (g:=ratNeg) ratNeg_polyTime hf
theorem invF_polyTime {f : W → W} (hf : PolyTime f) : PolyTime (invF f) :=
  polyTime_comp (g:=ratInvTotalW) ratInvTotalW_polyTime hf
theorem subF_polyTime {f g : W → W} (hf : PolyTime f) (hg : PolyTime g) : PolyTime (subF f g) :=
  addF_polyTime hf (negF_polyTime hg)

/-- In a record context `pairWords (pairWords sw regs) (pairWords lw fw)`: the register whose index
is `f fw`. -/
def lfW (f : W → W) (c : W) : W := lookW (pairWords (secondWord (firstWord c)) (f (secondWord (secondWord c))))

theorem lfW_polyTime (f : W → W) (hf : PolyTime f) : PolyTime (lfW f) :=
  polyTime_comp (g:=lookW) lookW_polyTime (pairWith_polyTime _ _
    (polyTime_comp (g:=secondWord) secondWord_polyTime firstWord_polyTime)
    (polyTime_comp (g:=f) hf (polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime)))

/-- Corner coordinates and normal height of a facet word. -/
def x0F : W → W := lfW (fun fw => firstWord (firstWord fw))
def y0F : W → W := lfW (fun fw => firstWord (secondWord (firstWord fw)))
def x1F : W → W := lfW (fun fw => firstWord (firstWord (secondWord fw)))
def y1F : W → W := lfW (fun fw => firstWord (secondWord (firstWord (secondWord fw))))
def x2F : W → W := lfW (fun fw => firstWord (firstWord (secondWord (secondWord fw))))
def y2F : W → W := lfW (fun fw => firstWord (secondWord (firstWord (secondWord (secondWord fw)))))
def nzF : W → W := lfW (fun fw => secondWord (secondWord (secondWord (secondWord (secondWord fw)))))

/-- Doubled physical area `2·((x1-x0)(y2-y0)-(y1-y0)(x2-x0))/(2·nz)`, on the registers
(the term structure of `LiteralBodyCertificate.physicalArea`). -/
def areaG : W → W :=
  mulF (constWord (ratWord 2))
    (mulF (addF (mulF (subF x1F x0F) (subF y2F y0F)) (negF (mulF (subF y1F y0F) (subF x2F x0F))))
      (invF (mulF (constWord (ratWord ((2:Nat):Rat))) nzF)))

theorem areaG_polyTime : PolyTime areaG := by
  have p1 := fun (f : W → W) (hf : PolyTime f) => lfW_polyTime f hf
  have f1 := firstWord_polyTime
  have s1 := secondWord_polyTime
  have hx0 : PolyTime x0F := p1 _ (polyTime_comp (g:=firstWord) f1 f1)
  have hy0 : PolyTime y0F := p1 _ (polyTime_comp (g:=firstWord) f1 (polyTime_comp (g:=secondWord) s1 f1))
  have hx1 : PolyTime x1F := p1 _ (polyTime_comp (g:=firstWord) f1 (polyTime_comp (g:=firstWord) f1 s1))
  have hy1 : PolyTime y1F := p1 _ (polyTime_comp (g:=firstWord) f1 (polyTime_comp (g:=secondWord) s1
    (polyTime_comp (g:=firstWord) f1 s1)))
  have hx2 : PolyTime x2F := p1 _ (polyTime_comp (g:=firstWord) f1 (polyTime_comp (g:=firstWord) f1
    (polyTime_comp (g:=secondWord) s1 s1)))
  have hy2 : PolyTime y2F := p1 _ (polyTime_comp (g:=firstWord) f1 (polyTime_comp (g:=secondWord) s1
    (polyTime_comp (g:=firstWord) f1 (polyTime_comp (g:=secondWord) s1 s1))))
  have hnz : PolyTime nzF := p1 _ (polyTime_comp (g:=secondWord) s1 (polyTime_comp (g:=secondWord) s1
    (polyTime_comp (g:=secondWord) s1 (polyTime_comp (g:=secondWord) s1 s1))))
  exact mulF_polyTime (constWord_polyTime _) (mulF_polyTime (addF_polyTime
    (mulF_polyTime (subF_polyTime hx1 hx0) (subF_polyTime hy2 hy0))
    (negF_polyTime (mulF_polyTime (subF_polyTime hy1 hy0) (subF_polyTime hx2 hx0))))
    (invF_polyTime (mulF_polyTime (constWord_polyTime _) hnz)))

/-- The sorted label word of the record context. -/
def slW (sortLabelW : W → W) (c : W) : W := sortLabelW (firstWord (secondWord c))

/-- One face record `pairWords lo (pairWords mid (pairWords hi area))`. -/
def recG (sortLabelW : W → W) : W → W :=
  pairWith (fun c => firstWord (slW sortLabelW c)) (pairWith (fun c => firstWord (secondWord (slW sortLabelW c)))
    (pairWith (fun c => secondWord (secondWord (slW sortLabelW c))) areaG))

theorem recG_polyTime (sortLabelW : W → W) (h : PolyTime sortLabelW) : PolyTime (recG sortLabelW) := by
  have hs : PolyTime (slW sortLabelW) :=
    polyTime_comp (g:=sortLabelW) h (polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime)
  exact pairWith_polyTime _ _ (polyTime_comp (g:=firstWord) firstWord_polyTime hs) (pairWith_polyTime _ _
    (polyTime_comp (g:=firstWord) firstWord_polyTime (polyTime_comp (g:=secondWord) secondWord_polyTime hs))
    (pairWith_polyTime _ _ (polyTime_comp (g:=secondWord) secondWord_polyTime
      (polyTime_comp (g:=secondWord) secondWord_polyTime hs)) areaG_polyTime))

theorem lfW_spec {u : Rat} {nodes : List Node} {sw lw fw : W} {f : W → W}
    {e : SectionC.DividedDifference.Expr} (h : IdxRep nodes (f fw) e) :
    lfW f (pairWords (pairWords sw (encodeList (nodes.map (valOf u)))) (pairWords lw fw))=
      ratWord (SectionC.PointwiseEvaluation.value u e) := by
  obtain ⟨n,hn,rfl⟩ := h
  simp only [lfW,firstWord_pair,secondWord_pair]
  exact lookW_env hn

theorem lfW_represents {u : Rat} {nodes : List Node} {sw lw fw : W} {f : W → W}
    {e : SectionC.DividedDifference.Expr} (h : IdxRep nodes (f fw) e) :
    Represents (lfW f (pairWords (pairWords sw (encodeList (nodes.map (valOf u)))) (pairWords lw fw)))
      (SectionC.PointwiseEvaluation.value u e) := by
  rw [lfW_spec h]; exact ratWord_represents _

theorem areaG_spec {sw : W} {s : Rat} {nodes : List Node} {lw fw : W}
    {f : SectionC.LiteralStellarBirth.EFacet} (hf : FacetRep nodes fw f) :
    Represents (areaG (pairWords (pairWords sw (encodeList (nodes.map (valOf (s*s))))) (pairWords lw fw)))
      (2*SectionC.PointwiseEvaluation.value (s*s) (SectionC.LiteralBodyCertificate.physicalArea f)) := by
  obtain ⟨w0,w1,w2,wn,rfl,⟨a0,b0,c0,rfl,hx0,hy0,_⟩,⟨a1,b1,c1,rfl,hx1,hy1,_⟩,⟨a2,b2,c2,rfl,hx2,hy2,_⟩,
    ⟨an,bn,cn,rfl,_,_,hnz⟩⟩ := hf
  generalize hc : pairWords (pairWords sw (encodeList (nodes.map (valOf (s*s))))) (pairWords lw
    (pairWords (pairWords a0 (pairWords b0 c0)) (pairWords (pairWords a1 (pairWords b1 c1))
      (pairWords (pairWords a2 (pairWords b2 c2)) (pairWords an (pairWords bn cn))))))=c
  have rx0 : Represents (x0F c) (SectionC.PointwiseEvaluation.value (s*s) f.p0.x) := by
    rw [← hc]; exact lfW_represents (by simpa using hx0)
  have ry0 : Represents (y0F c) (SectionC.PointwiseEvaluation.value (s*s) f.p0.y) := by
    rw [← hc]; exact lfW_represents (by simpa using hy0)
  have rx1 : Represents (x1F c) (SectionC.PointwiseEvaluation.value (s*s) f.p1.x) := by
    rw [← hc]; exact lfW_represents (by simpa using hx1)
  have ry1 : Represents (y1F c) (SectionC.PointwiseEvaluation.value (s*s) f.p1.y) := by
    rw [← hc]; exact lfW_represents (by simpa using hy1)
  have rx2 : Represents (x2F c) (SectionC.PointwiseEvaluation.value (s*s) f.p2.x) := by
    rw [← hc]; exact lfW_represents (by simpa using hx2)
  have ry2 : Represents (y2F c) (SectionC.PointwiseEvaluation.value (s*s) f.p2.y) := by
    rw [← hc]; exact lfW_represents (by simpa using hy2)
  have rnz : Represents (nzF c) (SectionC.PointwiseEvaluation.value (s*s) f.normal.z) := by
    rw [← hc]; exact lfW_represents (by simpa using hnz)
  have sub := fun {f g : W → W} {p q : Rat} (hf : Represents (f c) p) (hg : Represents (g c) q) =>
    (Represents.add hf (represents_neg hg) : Represents (subF f g c) (p + -q))
  have hcross : Represents (addF (mulF (subF x1F x0F) (subF y2F y0F)) (negF (mulF (subF y1F y0F) (subF x2F x0F))) c) _ :=
    Represents.add (Represents.mul (sub rx1 rx0) (sub ry2 ry0))
      (represents_neg (Represents.mul (sub ry1 ry0) (sub rx2 rx0)))
  have hden : Represents (invF (mulF (constWord (ratWord ((2:Nat):Rat))) nzF) c) _ :=
    represents_invTotal (Represents.mul (ratWord_represents ((2:Nat):Rat)) rnz)
  exact Represents.mul (ratWord_represents 2) (Represents.mul hcross hden)

theorem recG_spec (sortLabelW : W → W) (hsl : SortLabelWSpec sortLabelW) {sw : W} {s : Rat}
    {nodes : List Node} {lw fw : W} {q : SectionC.HistoryPlan.Labels}
    {f : SectionC.LiteralStellarBirth.EFacet} (hl : LabelRep lw q) (hf : FacetRep nodes fw f) :
    RepresentsFace (recG sortLabelW (pairWords (pairWords sw (encodeList (nodes.map (valOf (s*s)))))
      (pairWords lw fw))) (Con.facetRecord s (q,f)) := by
  obtain ⟨a,b,c,rfl,ha,hb,hc⟩ := hl
  obtain ⟨x,y,z,hxyz,hlab⟩ := hsl a b c
  have hq : (value a,value b,value c)=q := by rw [ha,hb,hc]
  rw [hq] at hlab
  refine ⟨x,y,z,areaG (pairWords (pairWords sw (encodeList (nodes.map (valOf (s*s))))) (pairWords
    (pairWords a (pairWords b c)) fw)),?_,?_,?_,?_,areaG_spec hf⟩
  · simp only [recG,slW,pairWith,firstWord_pair,secondWord_pair,hxyz]
  · show value x=(Con.sortLabel q).a; rw [← hlab]
  · show value y=(Con.sortLabel q).b; rw [← hlab]
  · show value z=(Con.sortLabel q).c; rw [← hlab]

/-- **Registered face records at the squeeze**: input
`pairWords B (pairWords cw (pairWords sw (encodeList lws)))`; REG2's `sortLabelW` is a parameter. -/
def recordsValW (sortLabelW : W → W) (w : W) : W :=
  mapWith (recG sortLabelW) (pairWords (pairWords (swOf w) (regsW w)) (zipW (pairWords (listOf w) (secondWord (cwOf w)))))

theorem recordsValW_polyTime (sortLabelW : W → W) (h : PolyTime sortLabelW) :
    PolyTime (recordsValW sortLabelW) :=
  polyTime_comp (g:=mapWith (recG sortLabelW)) (mapWith_polyTime _ (recG_polyTime sortLabelW h))
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ swOf_polyTime regsW_polyTime)
      (polyTime_comp (g:=zipW) zipW_polyTime (pairWith_polyTime _ _ listOf_polyTime
        (polyTime_comp (g:=secondWord) secondWord_polyTime cwOf_polyTime))))

theorem recordsValW_eval (sortLabelW : W → W) (hsl : SortLabelWSpec sortLabelW) (B cw sw : W)
    (nodes : List Node) (fs : List SectionC.LiteralStellarBirth.EFacet) (s : Rat) (lws : List W)
    (qs : List SectionC.HistoryPlan.Labels) (hc : CircuitsRep cw nodes fs) (hs : Represents sw s)
    (hfit : ∀n, n∈nodes → (valOf (s*s) n).length≤2*B.length+4) (hl : ListRel LabelRep lws qs) :
    ∃rws, recordsValW sortLabelW (pairWords B (pairWords cw (pairWords sw (encodeList lws))))=encodeList rws ∧
      ListRel RepresentsFace rws ((qs.zip fs).map (Con.facetRecord s)) := by
  have hreg := regsW_spec B cw sw (encodeList lws) nodes fs s hc hs hfit
  obtain ⟨p,pw,fws,rfl,_,_,hfr⟩ := hc
  refine ⟨((lws.zip fws).map pairPr).map (fun y => recG sortLabelW
    (pairWords (pairWords sw (encodeList (nodes.map (valOf (s*s))))) y)),?_,?_⟩
  · simp only [recordsValW,swOf,listOf,cwOf,firstWord_pair,secondWord_pair]
    rw [hreg,zipW_spec,mapWith_spec]
  · rw [List.map_map]
    exact listRel_map _ _ (listRel_zip hl hfr) (fun _ _ h => recG_spec sortLabelW hsl h.1 h.2)

end ConvexUnfolding.SectionI.Reg4
