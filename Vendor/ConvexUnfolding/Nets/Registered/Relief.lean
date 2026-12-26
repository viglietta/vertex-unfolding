module

public import ConvexUnfolding.Nets.Registered.Target
public import ConvexUnfolding.Nets.Registered.Tools
public import ConvexUnfolding.Nets.Heights.WordPrograms

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The registered relief vector of all 887 planned births

Module `ConvexUnfolding.Nets.Registered.Relief`.

`Con.relief N T ξ k = literalReliefs ρ_U ρ_L ε ξ b0 b1 b2 k` is,
for `k < 884`, `ρ_g·(template[k mod 68] + corr_k)` with `g = k/68`, `ρ_g = ρ_U` for `g < 4`
and `-ρ_L` otherwise, and `corr_k = ε·ξ^(k+1)` for the two active guards `g < 2` (the 136
perturbed reliefs) and `0` otherwise; the last three entries are the `floor_sqrt` baselines.

`reliefW` evaluates this vector on the input `pairWords x (1^H)`:
* a context word with the seven ingredients is computed once from S's registered programs
  (`upperW`, `lowerW`, `epsW`, `xiW`, `baselineW i`) at `T = targetW x` (`ConvexUnfolding.Nets.Registered.Target`),
  `N = nW x` and the unary `H`;
* for every fixed index `k` a fixed registered rational expression `entryW k` of the context
  (registered `qmul`/`qadd`/`qsub`, the power `ξ^(k+1)` by `k+1` fixed multiplications, the
  template value as a constant word);
* `listOf` collects the 887 outputs into one encoded list.

Proved (every `PolyTime` on all input words, no hypothesis):
* `reliefW_polyTime : PolyTime reliefW`;
* **`reliefW_spec (H : W → Nat) : Reg.ReliefWSpec reliefW H`**:
  on every valid `x`, `reliefW (pairWords x (1^(H x)))` is the encoded list of words
  representing `Con.relief (srcN x) (srcT x) (1/power (reliefExponent (H x))) k`,
  `k < FixedGuardData.plan.length = 887`.

No size or running-time premise is assumed; the meaning theorem holds for every valid word and
every height function `H`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg3

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents qadd qsub qmul qadd_polyTime
  qsub_polyTime qmul_polyTime qadd_represents qsub_represents qmul_represents zeroW zeroW_polyTime
  represents_zero)
open ConvexUnfolding.SectionI.Reg (ListRel ratWord ratWord_represents)
open ConvexUnfolding.SectionI.ReliefSelection (upperRelief lowerRelief reliefEpsilon reliefParameter
  baselineRelief)
open ConvexUnfolding.SectionI.ReliefSelection.Programs (upperW lowerW epsW xiW baselineW nW
  upperW_polyTime lowerW_polyTime epsW_polyTime xiW_polyTime baselineW_polyTime nW_polyTime
  upperW_represents lowerW_represents epsW_represents xiW_represents baselineW_represents nW_value)
open ConvexUnfolding.SectionC.FixedGuardData (templateReliefs)
open ConvexUnfolding.SectionC.FixedGuardConstruction (literalReliefs)

/-! ## The context of the seven ingredients -/

/-- `T` from the input `pairWords x (1^H)`. -/
def tA (a : Word) : Word := targetW (firstWord a)

/-- Context word `(ρ_U, ρ_L, ε, ξ, b0, b1, b2)`. -/
def ctxW : Word → Word :=
  pairWith (fun a => upperW (tA a)) (pairWith (fun a => lowerW (tA a))
    (pairWith (fun a => epsW (pairWords (nW (firstWord a)) (tA a))) (pairWith (fun a => xiW (secondWord a))
      (pairWith (fun a => baselineW 0 (tA a)) (pairWith (fun a => baselineW 1 (tA a))
        (fun a => baselineW 2 (tA a)))))))

theorem tA_polyTime : PolyTime tA := polyTime_comp (g:=targetW) targetW_polyTime firstWord_polyTime

theorem ctxW_polyTime : PolyTime ctxW := by
  have hU : PolyTime (fun a => upperW (tA a)) := polyTime_comp (g:=upperW) upperW_polyTime tA_polyTime
  have hL : PolyTime (fun a => lowerW (tA a)) := polyTime_comp (g:=lowerW) lowerW_polyTime tA_polyTime
  have hE : PolyTime (fun a => epsW (pairWords (nW (firstWord a)) (tA a))) :=
    polyTime_comp (g:=epsW) epsW_polyTime
      (pairWith_polyTime _ _ (polyTime_comp (g:=nW) nW_polyTime firstWord_polyTime) tA_polyTime)
  have hX : PolyTime (fun a => xiW (secondWord a)) := polyTime_comp (g:=xiW) xiW_polyTime secondWord_polyTime
  have hB : ∀i, PolyTime (fun a => baselineW i (tA a)) :=
    fun i => polyTime_comp (g:=baselineW i) (baselineW_polyTime i) tA_polyTime
  exact pairWith_polyTime _ _ hU (pairWith_polyTime _ _ hL (pairWith_polyTime _ _ hE
    (pairWith_polyTime _ _ hX (pairWith_polyTime _ _ (hB 0) (pairWith_polyTime _ _ (hB 1) (hB 2))))))

def s1 (c : Word) : Word := secondWord c
def s2 (c : Word) : Word := secondWord (s1 c)
def s3 (c : Word) : Word := secondWord (s2 c)
def s4 (c : Word) : Word := secondWord (s3 c)
def s5 (c : Word) : Word := secondWord (s4 c)
def uP (c : Word) : Word := firstWord c
def lP (c : Word) : Word := firstWord (s1 c)
def eP (c : Word) : Word := firstWord (s2 c)
def xP (c : Word) : Word := firstWord (s3 c)
def b0P (c : Word) : Word := firstWord (s4 c)
def b1P (c : Word) : Word := firstWord (s5 c)
def b2P (c : Word) : Word := secondWord (s5 c)

theorem s5_polyTime : PolyTime s5 :=
  secondWord_polyTime.comp (secondWord_polyTime.comp (secondWord_polyTime.comp
    (secondWord_polyTime.comp secondWord_polyTime)))
theorem uP_polyTime : PolyTime uP := firstWord_polyTime
theorem lP_polyTime : PolyTime lP := firstWord_polyTime.comp secondWord_polyTime
theorem eP_polyTime : PolyTime eP :=
  firstWord_polyTime.comp (secondWord_polyTime.comp secondWord_polyTime)
theorem xP_polyTime : PolyTime xP :=
  firstWord_polyTime.comp (secondWord_polyTime.comp (secondWord_polyTime.comp secondWord_polyTime))
theorem b0P_polyTime : PolyTime b0P :=
  firstWord_polyTime.comp (secondWord_polyTime.comp (secondWord_polyTime.comp
    (secondWord_polyTime.comp secondWord_polyTime)))
theorem b1P_polyTime : PolyTime b1P := firstWord_polyTime.comp s5_polyTime
theorem b2P_polyTime : PolyTime b2P := secondWord_polyTime.comp s5_polyTime

/-- The context represents the seven ingredients. -/
def CtxRep (c : Word) (U L E X B0 B1 B2 : Rat) : Prop :=
  Represents (uP c) U ∧ Represents (lP c) L ∧ Represents (eP c) E ∧ Represents (xP c) X ∧
    Represents (b0P c) B0 ∧ Represents (b1P c) B1 ∧ Represents (b2P c) B2

/-! ## One entry of the relief vector -/

/-- `ξ^n` by `n` fixed multiplications. -/
def powW : Nat → Word → Word
  | 0 => constWord (ratWord 1)
  | n+1 => qmul (powW n) xP

theorem powW_polyTime : ∀n, PolyTime (powW n)
  | 0 => constWord_polyTime _
  | n+1 => qmul_polyTime _ _ (powW_polyTime n) xP_polyTime

theorem powW_represents {c : Word} {X : Rat} (hX : Represents (xP c) X) :
    ∀n, Represents (powW n c) (X^n)
  | 0 => by simpa [powW,constWord] using ratWord_represents 1
  | n+1 => by
    rw [Rat.pow_succ]
    exact qmul_represents (powW_represents hX n) hX

/-- The registered entry `k` of the relief vector, a fixed expression of the context. -/
def entryW (k : Nat) : Word → Word :=
  if k<884 then
    qmul (if k/68<4 then uP else qsub zeroW lP)
      (qadd (constWord (ratWord (templateReliefs[k%68]?.getD 0)))
        (if k/68<2 then qmul eP (powW (k+1)) else zeroW))
  else if k=884 then b0P else if k=885 then b1P else b2P

theorem entryW_polyTime (k : Nat) : PolyTime (entryW k) := by
  unfold entryW
  split
  · apply qmul_polyTime
    · split
      · exact uP_polyTime
      · exact qsub_polyTime _ _ zeroW_polyTime lP_polyTime
    · apply qadd_polyTime _ _ (constWord_polyTime _)
      split
      · exact qmul_polyTime _ _ eP_polyTime (powW_polyTime _)
      · exact zeroW_polyTime
  · split
    · exact b0P_polyTime
    · split
      · exact b1P_polyTime
      · exact b2P_polyTime

theorem zeroW_represents (c : Word) : Represents (zeroW c) 0 := represents_zero

theorem entryW_represents (k : Nat) {c : Word} {U L E X B0 B1 B2 : Rat}
    (h : CtxRep c U L E X B0 B1 B2) :
    Represents (entryW k c) (literalReliefs U L E X B0 B1 B2 k) := by
  obtain ⟨hU,hL,hE,hX,h0,h1,h2⟩ := h
  delta literalReliefs
  unfold entryW
  by_cases hk : k<884
  · simp only [hk,ite_true]
    apply qmul_represents
    · by_cases hg : k/68<4
      · simp only [hg,ite_true]; exact hU
      · simp only [hg,ite_false]
        have := qsub_represents (zeroW_represents c) hL
        rwa [Rat.sub_eq_add_neg,Rat.zero_add] at this
    · apply qadd_represents (by simpa [constWord] using ratWord_represents _)
      by_cases hg : k/68<2
      · simp only [hg,ite_true]
        exact qmul_represents hE (powW_represents hX (k+1))
      · simp only [hg,ite_false]; exact zeroW_represents c
  · simp only [hk,ite_false]
    by_cases h4 : k=884
    · simp only [h4,ite_true]; exact h0
    · simp only [h4,ite_false]
      by_cases h5 : k=885
      · simp only [h5,ite_true]; exact h1
      · simp only [h5,ite_false]; exact h2

/-! ## The relief vector -/

/-- The 887 entry programs. -/
def entries : List (Word → Word) := (List.range 887).map entryW

theorem entries_polyTime : ∀f, f∈entries → PolyTime f := by
  intro f hf
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf
  exact entryW_polyTime k

/-- **The registered relief vector** of the 887 planned births; input `pairWords x (1^H)`. -/
def reliefW : Word → Word := fun a => listOf entries (ctxW a)

theorem reliefW_polyTime : PolyTime reliefW :=
  polyTime_comp (f:=ctxW) (g:=listOf entries) (listOf_polyTime entries entries_polyTime) ctxW_polyTime

/-- Seven-tuple word. -/
def tup7 (u l e x b0 b1 b2 : Word) : Word :=
  pairWords u (pairWords l (pairWords e (pairWords x (pairWords b0 (pairWords b1 b2)))))

theorem ctxW_eq (a : Word) : ctxW a=tup7 (upperW (tA a)) (lowerW (tA a))
    (epsW (pairWords (nW (firstWord a)) (tA a))) (xiW (secondWord a)) (baselineW 0 (tA a))
    (baselineW 1 (tA a)) (baselineW 2 (tA a)) := rfl

theorem tup7_rep (u l e x b0 b1 b2 : Word) {U L E X B0 B1 B2 : Rat} (hu : Represents u U)
    (hl : Represents l L) (he : Represents e E) (hx : Represents x X) (h0 : Represents b0 B0)
    (h1 : Represents b1 B1) (h2 : Represents b2 B2) : CtxRep (tup7 u l e x b0 b1 b2) U L E X B0 B1 B2 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [tup7,uP,lP,eP,xP,b0P,b1P,b2P,s1,s2,s3,s4,s5,firstWord_pair,secondWord_pair] <;>
    assumption

theorem ctxW_rep {x : Word} {src : BinarySource.Source} (hx : BinarySource.parse x=some src) (u : Word) :
    CtxRep (ctxW (pairWords x u)) (upperRelief (Interface.srcT x)) (lowerRelief (Interface.srcT x))
      (reliefEpsilon (Interface.srcN x) (Interface.srcT x)) (reliefParameter u.length)
      (baselineRelief 0 (Interface.srcT x)) (baselineRelief 1 (Interface.srcT x))
      (baselineRelief 2 (Interface.srcT x)) := by
  have hT : value (tA (pairWords x u))=Interface.srcT x := by
    rw [tA,firstWord_pair]; exact targetW_spec x src hx
  have h1 : 1≤value (tA (pairWords x u)) := by
    rw [hT]; exact SectionI.ReliefSelection.Programs.srcT_pos hx
  have hN : value (nW (firstWord (pairWords x u)))=Interface.srcN x := by
    rw [firstWord_pair]; exact nW_value hx
  have rU := upperW_represents _ h1
  have rL := lowerW_represents _ h1
  have rE := epsW_represents (nW (firstWord (pairWords x u))) _ h1
  have rX := xiW_represents (secondWord (pairWords x u))
  have r0 := baselineW_represents 0 _ h1
  have r1 := baselineW_represents 1 _ h1
  have r2 := baselineW_represents 2 _ h1
  rw [hT] at rU rL r0 r1 r2
  rw [hT,hN] at rE
  rw [secondWord_pair] at rX
  rw [ctxW_eq]
  exact tup7_rep _ _ _ _ _ _ _ rU rL rE (by rw [secondWord_pair]; exact rX) r0 r1 r2

/-- **`ReliefWSpec`**, for every height function `H`. -/
theorem reliefW_spec (H : Word → Nat) : Reg.ReliefWSpec reliefW H := by
  intro x src hx
  refine ⟨(List.range 887).map (fun k => entryW k (ctxW (pairWords x (List.replicate (H x) true)))),?_,?_⟩
  · simp only [reliefW,entries,listOf_spec,List.map_map]; rfl
  · rw [SectionC.FixedGuardData.plan_birth_count]
    have hc := ctxW_rep hx (List.replicate (H x) true)
    rw [List.length_replicate] at hc
    exact lr_map _ _ (fun k => entryW_represents k hc) _

end ConvexUnfolding.SectionI.Reg3
