module

public import ConvexUnfolding.Machines.Arithmetic.BinaryZero
public import ConvexUnfolding.Machines.GammaLift

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

One long-division comparison/subtraction phase. The divisor and old
remainder are copied bitwise, the frozen borrow machine is register-renamed,
and its actual decision selects whether to replace the remainder. All
scratch storage and every emitted quotient bit have counted semantics.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic.Division

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set)
open ConvexUnfolding.CNSVerifier (pull liftProgram lift_exec)

def Clean (r : Store) : Prop := r sourceReg=[] ∧ r firstCopyReg=[] ∧ r secondCopyReg=[]

def subEmbedding (i : Fin 7) : Fin 7 :=
  if i=0 then 4 else if i=1 then 6 else if i=2 then 0
  else if i=3 then 1 else if i=4 then 2 else if i=5 then 3 else 5

theorem subEmbedding_injective : Function.Injective subEmbedding := by
  change ∀i j : Fin 7, subEmbedding i=subEmbedding j → i=j
  decide +kernel

theorem subEmbedding_surjective : ∀j : Fin 7, ∃i : Fin 7, subEmbedding i=j := by decide +kernel

theorem sub_pull_injective (r s : Store) (h : pull subEmbedding r=pull subEmbedding s) : r=s := by
  funext j
  obtain ⟨i,rfl⟩ := subEmbedding_surjective j
  exact congrFun h i

def rawSub := liftProgram subEmbedding subLoop
def rawFinish (r : Store) : Store :=
  set (set (set r firstCopyReg []) secondCopyReg []) sourceReg
    ((difference (r firstCopyReg) (r secondCopyReg)).reverse++r sourceReg)

theorem pull_rawFinish (r : Store) :
    pull subEmbedding (rawFinish r)=
      subFinish (pull subEmbedding r) false (r firstCopyReg) (r secondCopyReg) := by
  change pull subEmbedding
      (set (set (set r (subEmbedding 0) []) (subEmbedding 1) [])
        (subEmbedding 2) ((difference (r firstCopyReg) (r secondCopyReg)).reverse++r sourceReg)) = _
  rw [CNSVerifier.pull_set subEmbedding subEmbedding_injective,
    CNSVerifier.pull_set subEmbedding subEmbedding_injective,
    CNSVerifier.pull_set subEmbedding subEmbedding_injective]
  rfl

theorem rawSub_runs (r : Store) :
    ∃t, t≤3*((r firstCopyReg).length+(r secondCopyReg).length)+3 ∧
      Exec rawSub rawSub.start r t
        (!less (r firstCopyReg) (r secondCopyReg),rawFinish r) := by
  obtain ⟨t,ht,he⟩ := subLoop_runs false (r firstCopyReg) (r secondCopyReg) (pull subEmbedding r) rfl rfl
  obtain ⟨out,hout,hpull,_⟩ := lift_exec subEmbedding subEmbedding_injective he r rfl
  have heq : out=rawFinish r :=
    sub_pull_injective out (rawFinish r) (hpull.trans (pull_rawFinish r).symm)
  subst out
  exact ⟨t,ht,hout⟩

def prepare := seq (copy remainderReg firstCopyReg sourceReg) (copy divisorReg secondCopyReg sourceReg)
def prepareEncoding := copyMapEncoding.sum copyMapEncoding
def prepared (r : Store) : Store := set (set r firstCopyReg (r remainderReg)) secondCopyReg (r divisorReg)

theorem prepare_runs (r : Store) (hc : Clean r) :
    Exec prepare prepare.start r (5*((r remainderReg).length+(r divisorReg).length)+12)
      (true,prepared r) := by
  have h1 := exec_copy remainderReg firstCopyReg sourceReg (by decide) (by decide) (by decide) r hc.1
  have h2 := exec_copy divisorReg secondCopyReg sourceReg (by decide) (by decide) (by decide)
    (set r firstCopyReg (r remainderReg)) (by simpa using hc.1)
  have he := exec_seq (copy remainderReg firstCopyReg sourceReg)
    (copy divisorReg secondCopyReg sourceReg) h1 h2
  have ht : (r firstCopyReg).length+5*(r remainderReg).length+6+
      (((set r firstCopyReg (r remainderReg)) secondCopyReg).length+
       5*((set r firstCopyReg (r remainderReg)) divisorReg).length+6)=
      5*((r remainderReg).length+(r divisorReg).length)+12 := by
    simp [hc.2.1,hc.2.2]
    omega
  rw [ht] at he
  exact he

def trySubtract := seq prepare rawSub
def trySubtractEncoding := prepareEncoding.sum addLoopEncoding
def tried (r : Store) : Store :=
  set r sourceReg (difference (r remainderReg) (r divisorReg)).reverse

theorem trySubtract_runs (r : Store) (hc : Clean r) :
    ∃t, t≤8*((r remainderReg).length+(r divisorReg).length)+15 ∧
      Exec trySubtract trySubtract.start r t
        (!less (r remainderReg) (r divisorReg),tried r) := by
  have hp := prepare_runs r hc
  obtain ⟨t,ht,he⟩ := rawSub_runs (prepared r)
  have hout : rawFinish (prepared r)=tried r := by
    funext j
    by_cases h0 : j=sourceReg
    · subst j; simp [rawFinish,prepared,tried,hc.1]
    · by_cases h4 : j=firstCopyReg
      · subst j; simp [rawFinish,prepared,tried,hc.2.1]
      · by_cases h6 : j=secondCopyReg
        · subst j; simp [rawFinish,prepared,tried,hc.2.2]
        · simp [rawFinish,prepared,tried,StackMachine.set,h0,h4,h6]
  have hbound : t≤3*((r remainderReg).length+(r divisorReg).length)+3 := by
    simpa [prepared] using ht
  have he' : Exec rawSub rawSub.start (prepared r) t
      (!less (r remainderReg) (r divisorReg),tried r) := by
    rw [hout] at he
    simpa [prepared] using he
  exact ⟨5*((r remainderReg).length+(r divisorReg).length)+12+t,by omega,
    exec_seq prepare rawSub hp he'⟩

def acceptDifference := seq (clear remainderReg)
  (seq (transfer sourceReg remainderReg) (push quotientReg true))
def rejectDifference := seq (clear sourceReg) (push quotientReg false)
def acceptDifferenceEncoding := Encoding.bool.sum ((Encoding.fin 3).sum Encoding.bool)
def rejectDifferenceEncoding := Encoding.bool.sum Encoding.bool

def acceptedDifference (r : Store) : Store :=
  set (set r remainderReg (difference (r remainderReg) (r divisorReg))) quotientReg (true::r quotientReg)
def rejectedDifference (r : Store) : Store := set r quotientReg (false::r quotientReg)

theorem acceptDifference_runs (r : Store) (hc : Clean r) :
    Exec acceptDifference acceptDifference.start (tried r)
      ((r remainderReg).length+2*(difference (r remainderReg) (r divisorReg)).length+6)
      (true,acceptedDifference r) := by
  let p := set (tried r) remainderReg []
  let q := set (set p sourceReg []) remainderReg ((p sourceReg).reverse++p remainderReg)
  have h1 := exec_clear remainderReg (tried r)
  have h2 := exec_transfer sourceReg remainderReg (by decide) p
  have h3 := exec_push quotientReg true q
  have he := exec_seq (clear remainderReg) _ h1
    (exec_seq (transfer sourceReg remainderReg) (push quotientReg true) h2 h3)
  have hout : set q quotientReg (true::q quotientReg)=acceptedDifference r := by
    funext j
    by_cases hq : j=quotientReg
    · subst j; simp [q,p,tried,acceptedDifference]
    · by_cases hr : j=remainderReg
      · subst j; simp [q,p,tried,acceptedDifference]
      · by_cases hs : j=sourceReg
        · subst j; simp [q,p,tried,acceptedDifference,hc.1]
        · simp [q,p,tried,acceptedDifference,StackMachine.set,hq,hr,hs]
  have htime : ((tried r) remainderReg).length+2+((2*(p sourceReg).length+2)+2)=
      (r remainderReg).length+2*(difference (r remainderReg) (r divisorReg)).length+6 := by
    simp [p,tried]
    omega
  rw [hout,htime] at he
  exact he

theorem rejectDifference_runs (r : Store) (hc : Clean r) :
    Exec rejectDifference rejectDifference.start (tried r)
      ((difference (r remainderReg) (r divisorReg)).length+4) (true,rejectedDifference r) := by
  have h1 := exec_clear sourceReg (tried r)
  have h2 := exec_push quotientReg false (set (tried r) sourceReg [])
  have he := exec_seq (clear sourceReg) (push quotientReg false) h1 h2
  have hout : set (set (tried r) sourceReg []) quotientReg
      (false::(set (tried r) sourceReg []) quotientReg)=rejectedDifference r := by
    have hh : set (tried r) sourceReg []=r := by
      unfold tried
      rw [set_overwrite,←hc.1,set_unchanged]
    rw [hh]
    rfl
  have htime : ((tried r) sourceReg).length+2+2=
      (difference (r remainderReg) (r divisorReg)).length+4 := by simp [tried,Nat.add_assoc]
  rw [hout,htime] at he
  exact he

def reduceProgram := StackThreeSAT.branchResult trySubtract acceptDifference rejectDifference
def reduceProgramEncoding := trySubtractEncoding.sum (acceptDifferenceEncoding.sum rejectDifferenceEncoding)

def reduced (r : Store) : Store :=
  let next := reduceRemainder (r remainderReg) (r divisorReg)
  set (set r remainderReg next.2) quotientReg (next.1::r quotientReg)

/-- One complete remainder update, with one actual comparison/subtraction
and one emitted quotient bit, has a proved linear instruction budget. -/
theorem reduceProgram_runs (r : Store) (hc : Clean r) :
    ∃t, t≤11*(r remainderReg).length+10*(r divisorReg).length+21 ∧
      Exec reduceProgram reduceProgram.start r t (true,reduced r) := by
  obtain ⟨t,ht,he⟩ := trySubtract_runs r hc
  have hlen := difference_length (r remainderReg) (r divisorReg)
  cases hl : less (r remainderReg) (r divisorReg)
  · have hh : Exec trySubtract trySubtract.start r t (true,tried r) := by
      simpa [hl] using he
    have hf := acceptDifference_runs r hc
    have hout : acceptedDifference r=reduced r := by simp [acceptedDifference,reduced,reduceRemainder,hl]
    rw [hout] at hf
    exact ⟨t+((r remainderReg).length+2*(difference (r remainderReg) (r divisorReg)).length+6),
      by omega,StackThreeSAT.exec_branchResult_true trySubtract _ _ hh hf⟩
  · have hh : Exec trySubtract trySubtract.start r t (false,tried r) := by
      simpa [hl] using he
    have hf := rejectDifference_runs r hc
    have hout : rejectedDifference r=reduced r := by
      simp [rejectedDifference,reduced,reduceRemainder,hl,set_unchanged]
    rw [hout] at hf
    exact ⟨t+((difference (r remainderReg) (r divisorReg)).length+4),
      by omega,StackThreeSAT.exec_branchResult_false trySubtract _ _ hh hf⟩

theorem reduced_clean (r : Store) (hc : Clean r) : Clean (reduced r) := by
  simpa [Clean,reduced] using hc

end ConvexUnfolding.TargetRuntime.BinaryArithmetic.Division
