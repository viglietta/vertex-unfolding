module

public import ConvexUnfolding.Nets.Registered.Specs
public import ConvexUnfolding.Nets.Registered.BudgetSpecs

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered `Con.Cp`, `Con.Cv`

Module `ConvexUnfolding.Nets.Registered.CpCv`, namespace `ConvexUnfolding.SectionI.Reg2`.

Proved (every `PolyTime` is the unchanged `Complexity.PolyTime`, on every input word):

* `value0_totalJet : PointwiseEvaluation.value 0 e = (totalJet e).value` for every circuit `e`
  (so the reference points `Con.refPoint` are the register values at `u = 0`);
* `natBits_length : (natBits n).length = bitLength n`, `lenW` (binary length of a word);
* `ratBitsW` with `ratBitsW_ratWord : value (ratBitsW (ratWord q)) = Con.ratBits q`;
* `maxFoldW` (registered maximum of an encoded list of binary words);
* `cpcvWOf labelsW` with `cpcvWOf_polyTime` (given `PolyTime labelsW`) and
  `cpcvWOf_spec : LabelsSpecU labelsW → CpCvWSpec' (cpcvWOf labelsW)`.

The register values at `u = 0` are computed by REG4's budgeted SSA evaluator `Reg4.regsW` at the
squeeze word of `0` (`s = 0`, `s*s = 0`); its meaning needs exactly `NodesFit0 B nodes`
(`Reg4.fit_of_nodesFit`). The vertex register triples come from `vertWOf labelsW`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg2

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.SignedRationalNormalization (encode)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents represents_zero)
open ConvexUnfolding.SectionF.SignedRationalField (lessOf)
open ConvexUnfolding.SectionC.ExprSafety (totalJet)
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)
open ConvexUnfolding.SectionI.Reg (ListRel natBits natBits_value ratWord mapWith mapWith_spec mapWith_polyTime
  succW succW_polyTime succW_length LabelsSpecU PointRep CircuitsRep NodesFit)
open ConvexUnfolding.SectionI.Reg4 (regsW regsW_spec regsW_polyTime valOf lookW lookW_spec lookW_polyTime
  fit_of_nodesFit)
open ConvexUnfolding.SectionC.CircuitProgram (Node)

/-! ## Reference values are register values at `u = 0` -/

theorem value0_totalJet (e : SectionC.DividedDifference.Expr) :
    SectionC.PointwiseEvaluation.value 0 e=(totalJet e).value := by
  induction e with
  | const q => rfl
  | param => rfl
  | neg e ih =>
    show -(SectionC.PointwiseEvaluation.value 0 e)=(totalJet e).neg.value
    rw [ih]; rfl
  | add e f ihe ihf =>
    show SectionC.PointwiseEvaluation.value 0 e+SectionC.PointwiseEvaluation.value 0 f=
      ((totalJet e).add (totalJet f)).value
    rw [ihe,ihf]; rfl
  | mul e f ihe ihf =>
    show SectionC.PointwiseEvaluation.value 0 e*SectionC.PointwiseEvaluation.value 0 f=
      ((totalJet e).mul (totalJet f)).value
    rw [ihe,ihf]; rfl
  | inv e ih =>
    show 1/SectionC.PointwiseEvaluation.value 0 e=(totalJet e).inv.value
    rw [ih]; rfl

/-! ## Bit sizes -/

theorem canonical_bitLength (t : W) (hc : Canonical t) : bitLength (value t)=t.length := by
  by_cases hz : t=[]
  · subst hz; rfl
  · have hlo := canonical_lower t hc hz
    have hhi := value_lt_pow t
    have hne : value t≠0 := by
      have : 0<2^(t.length-1) := Nat.pow_pos (by decide)
      omega
    have hl : t.length≠0 := fun h => hz (List.length_eq_zero_iff.mp h)
    have h1 : t.length-1≤(value t).log2 := (Nat.le_log2 hne).mpr hlo
    have h2 : (value t).log2<t.length := (Nat.log2_lt hne).mpr hhi
    simp only [bitLength,hne,ite_false]
    omega

theorem natBits_canonical (n : Nat) : Canonical (natBits n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold natBits
    by_cases h : n=0
    · simp only [h,↓reduceDIte]; exact Or.inl rfl
    · simp only [h,↓reduceDIte]
      rcases ih (n/2) (by omega) with h0|⟨bs,hb⟩
      · have hv := natBits_value (n/2)
        rw [h0] at hv
        have hv' : n/2=0 := by simpa [value] using hv.symm
        have h1 : n%2=1 := by omega
        right; refine ⟨[],?_⟩; rw [h0]; simp [h1]
      · right; refine ⟨decide (n%2=1)::bs,?_⟩; rw [hb]; rfl

theorem natBits_length (n : Nat) : (natBits n).length=bitLength n := by
  have := canonical_bitLength (natBits n) (natBits_canonical n)
  rw [natBits_value] at this
  exact this.symm

/-- Binary word of the length of a word. -/
def lenW : W → W := iterateWith succW (constWord []) (fun w => w)

theorem lenW_value (w : W) : value (lenW w)=w.length := by
  simp only [lenW,iterateWith,constWord,iter_succW_value]
  simp [value]

theorem lenW_polyTime : PolyTime lenW :=
  iterateWith_polyTime _ _ _ (iterateWord_polyTime_of_additive succW succW_polyTime 2 succW_length)
    (constWord_polyTime []) polyTime_id

theorem ratBits_eq (q : Rat) : Con.ratBits q=max (bitLength q.num.natAbs) (bitLength q.den) := rfl

/-- Bit size `max(|num|, |den|)` of a canonical rational word. -/
def ratBitsW : W → W :=
  maxW (fun r => lenW (firstWord (secondWord r))) (fun r => lenW (secondWord (secondWord r)))

theorem ratBitsW_polyTime : PolyTime ratBitsW :=
  maxW_polyTime (polyTime_comp (g:=lenW) lenW_polyTime (polyTime_comp (g:=firstWord) firstWord_polyTime
    secondWord_polyTime)) (polyTime_comp (g:=lenW) lenW_polyTime (polyTime_comp (g:=secondWord)
    secondWord_polyTime secondWord_polyTime))

theorem ratBitsW_ratWord (q : Rat) : value (ratBitsW (ratWord q))=Con.ratBits q := by
  simp only [ratBitsW,maxW_value,ratWord,encode,firstWord_pair,secondWord_pair,lenW_value,natBits_length,
    ratBits_eq]

/-! ## Registered maximum of a list of binary words -/

def maxStep : W → W := maxW firstWord secondWord

/-- `value (maxFoldW (encodeList ws)) = maximum of the values` (`0` for the empty list). -/
def maxFoldW : W → W := fun w => foldWord maxStep (pairWords [] w)

theorem foldl_maxStep (ws : List W) (acc : W) :
    value (ws.foldl (fun a x => maxStep (pairWords a x)) acc)=max (value acc) ((ws.map value).foldr max 0) := by
  induction ws generalizing acc with
  | nil => simp
  | cons x ws ih =>
    rw [List.foldl_cons,ih]
    simp only [maxStep,maxW_value,firstWord_pair,secondWord_pair,List.map_cons,List.foldr_cons]
    omega

theorem maxFoldW_value (ws : List W) : value (maxFoldW (encodeList ws))=(ws.map value).foldr max 0 := by
  simp only [maxFoldW,foldWord_spec,foldl_maxStep]
  simp [value]

theorem maxFoldW_polyTime : PolyTime maxFoldW := by
  have hs : PolyTime maxStep := maxW_polyTime firstWord_polyTime secondWord_polyTime
  have hf := foldWord_polyTime maxStep hs 1 0 (fun acc x => by
    have := condWord_length (lessOf firstWord secondWord) secondWord firstWord (pairWords acc x)
    simp only [firstWord_pair,secondWord_pair] at this
    show (condWord (lessOf firstWord secondWord) secondWord firstWord (pairWords acc x)).length≤_
    omega)
  exact polyTime_comp (g:=foldWord maxStep) hf (pair_const_polyTime [] _ polyTime_id)

/-! ## Per-point bit sizes and assembly -/

/-- On `pairWords table pointWord`: `max (bits x) (bits y)` of the looked-up register words. -/
def cpPtW : W → W :=
  maxW (fun a => ratBitsW (lookW (pairWords (firstWord a) (firstWord (secondWord a)))))
    (fun a => ratBitsW (lookW (pairWords (firstWord a) (firstWord (secondWord (secondWord a))))))
/-- On `pairWords table pointWord`: `bits z`. -/
def hPtW : W → W := fun a => ratBitsW (lookW (pairWords (firstWord a) (secondWord (secondWord (secondWord a)))))

/-- The rational word of `0`, used as the squeeze word for evaluation at `u = 0*0 = 0`. -/
def zeroW : W := encode false [] [true]

/-- Register values at `u = 0` from `pairWords B (pairWords nw circuitWord)`. -/
def tableW : W → W := fun a => regsW (pairWords (firstWord a) (pairWords (secondWord (secondWord a)) (pairWords zeroW [])))
/-- The vertex register triples. -/
def pwsW (labelsW : W → W) : W → W := fun a => vertWOf labelsW (secondWord a)
def cpW (labelsW : W → W) : W → W := fun a => maxFoldW (mapWith cpPtW (pairWords (tableW a) (pwsW labelsW a)))
def hW (labelsW : W → W) : W → W := fun a => maxFoldW (mapWith hPtW (pairWords (tableW a) (pwsW labelsW a)))

/-- **Registered `Con.Cp`, `Con.Cv`** on `pairWords B (pairWords nw circuitWord)`. -/
def cpcvWOf (labelsW : W → W) : W → W := pairWith (cpW labelsW) (maxW (cpW labelsW) (hW labelsW))

theorem cpcvWOf_polyTime (labelsW : W → W) (hL : PolyTime labelsW) : PolyTime (cpcvWOf labelsW) := by
  have f1 := firstWord_polyTime
  have s1 := secondWord_polyTime
  have hT : PolyTime tableW :=
    polyTime_comp (g:=regsW) regsW_polyTime (pairWith_polyTime _ _ f1 (pairWith_polyTime _ _
      (polyTime_comp (g:=secondWord) s1 s1) (constWord_polyTime _)))
  have hP : PolyTime (pwsW labelsW) := polyTime_comp (g:=vertWOf labelsW) (vertWOf_polyTime labelsW hL) s1
  have hlk : ∀p : W → W, PolyTime p → PolyTime (fun a => ratBitsW (lookW (pairWords (firstWord a) (p (secondWord a))))) :=
    fun p hp => polyTime_comp (g:=ratBitsW) ratBitsW_polyTime (polyTime_comp (g:=lookW) lookW_polyTime
      (pairWith_polyTime _ _ f1 (polyTime_comp (g:=p) hp s1)))
  have hcp : PolyTime cpPtW :=
    maxW_polyTime (hlk firstWord f1) (hlk (fun w => firstWord (secondWord w)) (polyTime_comp (g:=firstWord) f1 s1))
  have hh : PolyTime hPtW := hlk (fun w => secondWord (secondWord w)) (polyTime_comp (g:=secondWord) s1 s1)
  have hC : PolyTime (cpW labelsW) :=
    polyTime_comp (g:=maxFoldW) maxFoldW_polyTime (polyTime_comp (g:=mapWith cpPtW) (mapWith_polyTime _ hcp)
      (pairWith_polyTime _ _ hT hP))
  have hH : PolyTime (hW labelsW) :=
    polyTime_comp (g:=maxFoldW) maxFoldW_polyTime (polyTime_comp (g:=mapWith hPtW) (mapWith_polyTime _ hh)
      (pairWith_polyTime _ _ hT hP))
  exact pairWith_polyTime _ _ hC (maxW_polyTime hC hH)

theorem refPoint_eq (o : SectionD.BinarySourceAssembly.Output) (v : Nat) :
    Con.refPoint o v=⟨(totalJet (Con.vertexE3 o v).x).value,(totalJet (Con.vertexE3 o v).y).value,
      (totalJet (Con.vertexE3 o v).z).value⟩ := rfl
theorem Cp_eq (o : SectionD.BinarySourceAssembly.Output) : Con.Cp o=Con.maxList ((List.range (Con.vertexCount o)).map
    fun v => max (Con.ratBits (Con.refPoint o v).x) (Con.ratBits (Con.refPoint o v).y)) := rfl
theorem heightBits_eq (o : SectionD.BinarySourceAssembly.Output) : Con.heightBits o=Con.maxList
    ((List.range (Con.vertexCount o)).map fun v => Con.ratBits (Con.refPoint o v).z) := rfl
theorem Cv_eq (o : SectionD.BinarySourceAssembly.Output) : Con.Cv o=max (Con.Cp o) (Con.heightBits o) := rfl
theorem maxList_eq (l : List Nat) : Con.maxList l=l.foldr max 0 := rfl

theorem map_eq_range {α : Type} (l : List α) (G : α → Nat) (F : Nat → Nat)
    (h : ∀v (hv : v<l.length), G (l[v]'hv)=F v) : l.map G=(List.range l.length).map F := by
  apply List.ext_getElem (by simp)
  intro v h1 h2
  simp only [List.getElem_map,List.getElem_range]
  exact h v (by simpa using h1)

/-- Looking up an index word of a register gives the canonical word of its value at `0`. -/
theorem look_idx (nodes : List Node) (iw : W) (e : SectionC.DividedDifference.Expr)
    (h : Reg.IdxRep nodes iw e) :
    value (ratBitsW (lookW (pairWords (encodeList (nodes.map (valOf (0*0)))) iw)))=Con.ratBits (totalJet e).value := by
  obtain ⟨n,hn,he⟩ := h
  rw [lookW_spec _ iw (valOf (0*0) n) (by simp [hn]),valOf,ratBitsW_ratWord,Rat.mul_zero,he,value0_totalJet]

theorem cpcvWOf_spec (labelsW : W → W) (hL : LabelsSpecU labelsW) : CpCvWSpec' (cpcvWOf labelsW) := by
  intro B o nw w nodes hn hb hc hcov hfit
  obtain ⟨pws,hp,hlen,hpt⟩ := vertWOf_spec labelsW hL o nw w nodes hn hb hc
  have htab : regsW (pairWords B (pairWords w (pairWords zeroW [])))=encodeList (nodes.map (valOf (0*0))) := by
    obtain ⟨p,pw,fws,rfl,hpr,hrun,hf⟩ := hc
    exact regsW_spec B _ zeroW [] nodes o.facets 0 ⟨p,pw,fws,rfl,hpr,hrun,hf⟩ represents_zero
      (by rw [Rat.mul_zero]; exact fit_of_nodesFit hfit)
  -- the vertex expression of every label in range
  have hE : ∀v (hv : v<pws.length), PointRep nodes (pws[v]'hv) (Con.vertexE3 o v) := by
    intro v hv
    have hs := hcov v (by omega)
    obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp hs
    have : Con.vertexE3 o v=e := by show (Con.vertexExpr o v).getD ⟨0,0,0⟩=e; rw [he]; rfl
    rw [this]; exact hpt v hv e he
  generalize hT : encodeList (nodes.map (valOf (0*0)))=T at htab
  have hcpv : ((pws.map (fun pw => cpPtW (pairWords T pw))).map value)=
      (List.range (Con.vertexCount o)).map
        (fun v => max (Con.ratBits (Con.refPoint o v).x) (Con.ratBits (Con.refPoint o v).y)) := by
    rw [← hlen,List.map_map]
    apply map_eq_range
    intro v hv
    obtain ⟨ix,iy,iz,hpw,hx,hy,_⟩ := hE v hv
    simp only [Function.comp_apply]
    rw [hpw,refPoint_eq]
    simp only [cpPtW,maxW_value,firstWord_pair,secondWord_pair]
    rw [← hT,look_idx nodes ix _ hx,look_idx nodes iy _ hy]
  have hhv : ((pws.map (fun pw => hPtW (pairWords T pw))).map value)=
      (List.range (Con.vertexCount o)).map (fun v => Con.ratBits (Con.refPoint o v).z) := by
    rw [← hlen,List.map_map]
    apply map_eq_range
    intro v hv
    obtain ⟨ix,iy,iz,hpw,_,_,hz⟩ := hE v hv
    simp only [Function.comp_apply]
    rw [hpw,refPoint_eq]
    simp only [hPtW,firstWord_pair,secondWord_pair]
    rw [← hT,look_idx nodes iz _ hz]
  have hcpW : value (cpW labelsW (pairWords B (pairWords nw w)))=Con.Cp o := by
    simp only [cpW,tableW,pwsW,firstWord_pair,secondWord_pair]
    rw [htab,hp,mapWith_spec,maxFoldW_value,hcpv,Cp_eq,maxList_eq]
  have hhW : value (hW labelsW (pairWords B (pairWords nw w)))=Con.heightBits o := by
    simp only [hW,tableW,pwsW,firstWord_pair,secondWord_pair]
    rw [htab,hp,mapWith_spec,maxFoldW_value,hhv,heightBits_eq,maxList_eq]
  refine ⟨_,_,rfl,hcpW,?_⟩
  rw [maxW_value,hcpW,hhW,Cv_eq]

end ConvexUnfolding.SectionI.Reg2
