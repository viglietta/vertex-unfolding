import Bridge.TwoProgram
import Complexity.StackThreeSAT
import Complexity.Composition

namespace Bridge.TwoRows
open Complexity SAT ThreeSAT
open StackThreeSAT
open StackMachine (Registers set)
open StackTableauEmitterCompile (writeValues_append)
open ChainThreeSAT (chainEnd chainClause chainCNF)

set_option maxHeartbeats 800000

def source (M : Machine) (c k : Nat) (w : Complexity.Word) :=
  system (Sim.size M (Sim.width c k w)) (Sim.initFormula M c k w) (Sim.formula M c k w)

def shorter (F : CNF) := chainCNF (SAT.encode F).length F

private theorem literals_read (c : Clause) (r : Registers 7) (rest : SAT.Word)
    (h : r input = writeValues encodeLiteral c ++ rest) :
    ∃ u, literalsStep c.length r = some u ∧ u input = rest ∧
      (u fresh).length = (r fresh).length + c.length ∧
      ((unitFinish u false) count).length = (r count).length + (chainEnd (r fresh).length c).length ∧
      (unitFinish u false) output =
        writeValues encodeClause (chainEnd (r fresh).length c) ++ r output := by
  induction c generalizing r with
  | nil =>
    exact ⟨r,rfl,by simpa [writeValues] using h,rfl,rfl,by
      simp [chainEnd,unitFinish,writeValues,neg,count,output]⟩
  | cons l c ih =>
    let u := chainLiteralFinish (set r inner (List.replicate c.length true)) l
      (writeValues encodeLiteral c ++ rest)
    have hs : literalStep (set r inner (List.replicate c.length true)) = some u := by
      change r 0 = _ at h
      simp [literalStep,inner,input,h,writeValues,List.append_assoc,u]
    have hu : u input = writeValues encodeLiteral c ++ rest := by
      simp [u,chainLiteralFinish,input,work,count,output,fresh]
    have hf : (u fresh).length = (r fresh).length + 1 := by
      simp [u,chainLiteralFinish,inner,fresh,output,count]
    have hc : (u count).length = (r count).length + 1 := by
      simp [u,chainLiteralFinish,inner,count]
    have ho : u output =
        encodeClause (implicationClause (r fresh).length l) ++ r output := by
      simp [u,chainLiteralFinish,inner,output,count,fresh]
    obtain ⟨q,e,hq,fq,cq,oq⟩ := ih u hu
    refine ⟨q,?_,hq,?_,?_,?_⟩
    · simp [literalsStep,hs,e]
    · rw [fq,hf,List.length_cons]; omega
    · rw [cq,hc,hf,chainEnd,List.length_append,List.length_singleton]; omega
    · rw [oq,hf,ho,chainEnd,writeValues_append]
      simp [writeValues,List.append_assoc]

private theorem clause_read (c : Clause) (r : Registers 7) (rest : SAT.Word)
    (h : r input = encodeClause c ++ rest) :
    ∃ u, clauseStep r = some u ∧ u input = rest ∧
      (u fresh).length = (r fresh).length + c.length + 1 ∧
      (u count).length = (r count).length + (chainClause (r fresh).length c).length ∧
      u output = writeValues encodeClause (chainClause (r fresh).length c) ++ r output := by
  let tail := writeValues encodeLiteral c ++ rest
  let s := unitFinish (set (set r input tail) inner (List.replicate c.length true)) true
  have hs : s input = tail := by simp [s,unitFinish,input,inner,count,output]
  have hf : (s fresh).length = (r fresh).length := by
    simp [s,unitFinish,fresh,count,output,input,inner]
  have hc : (s count).length = (r count).length + 1 := by
    simp [s,unitFinish,count,input,inner]
  have ho : s output = encodeClause [pos (r fresh).length] ++ r output := by
    simp [s,unitFinish,output,count,input,inner,fresh,pos]
  obtain ⟨u,e,hu,fu,cu,ou⟩ := literals_read c s rest hs
  refine ⟨set (unitFinish u false) fresh (true :: u fresh),?_,?_,?_,?_,?_⟩
  · have ha : readNat (r input) = some (c.length,tail) := by
      simp [h,encodeClause,writeList,List.append_assoc,tail]
    simp only [clauseStep,ha,Option.bind_eq_bind,Option.bind]
    rw [show literalsStep _ _ = _ from e]
    rfl
  · change u 0 = rest at hu
    simp [unitFinish,hu,input,count,output,fresh]
  · simp [fu,hf]
  · rw [StackMachine.set_other _ (by decide : count ≠ fresh),cu,hf,hc,chainClause,List.length_append,
        List.length_singleton]
    omega
  · rw [StackMachine.set_other _ (by decide : output ≠ fresh),ou,hf,ho,chainClause,writeValues_append]
    simp [writeValues,List.append_assoc]

private theorem clauses_read (F : CNF) (r : Registers 7)
    (h : r input = writeValues encodeClause F) :
    ∃ u, clausesStep F.length r = some u ∧ u input = [] ∧
      (u count).length = (r count).length + (chainCNF (r fresh).length F).length ∧
      u output = writeValues encodeClause (chainCNF (r fresh).length F) ++ r output := by
  induction F generalizing r with
  | nil => exact ⟨r,rfl,h,rfl,rfl⟩
  | cons c F ih =>
    let s := set r outer (List.replicate F.length true)
    have hs : s input = encodeClause c ++ writeValues encodeClause F :=
      (StackMachine.set_other _ (by decide : input ≠ outer) _).trans h
    have hf : s fresh = r fresh := StackMachine.set_other _ (by decide : fresh ≠ outer) _
    have hc : s count = r count := StackMachine.set_other _ (by decide : count ≠ outer) _
    have ho : s output = r output := StackMachine.set_other _ (by decide : output ≠ outer) _
    obtain ⟨u,e,hu,fu,cu,ou⟩ := clause_read c s _ hs
    obtain ⟨v,g,hv,cv,ov⟩ := ih u hu
    refine ⟨v,?_,hv,?_,?_⟩
    · simp only [List.length_cons,clausesStep]
      rw [e]
      exact g
    · rw [cv,fu,cu,hf,hc,chainCNF,List.length_append]
      omega
    · rw [ov,fu,ou,hf,ho,chainCNF,writeValues_append,List.append_assoc]

theorem stack_chain (F : CNF) : StackThreeSAT.reduceWord (SAT.encode F) =
    SAT.encode (shorter F) := by
  let r := preparedRegisters (SAT.encode F)
  let s := set (set r input (writeValues encodeClause F)) outer (List.replicate F.length true)
  have hr : readNat (r input) = some (F.length,writeValues encodeClause F) := by
    change readNat (SAT.encode F) = _
    simp [SAT.encode,writeList]
  have hs : s input = writeValues encodeClause F := by simp [s,input,outer]
  have hf : (s fresh).length = (SAT.encode F).length := by
    simp [s,r,preparedRegisters,input,fresh,outer]
  have hc : s count = [] := rfl
  have ho : s output = [] := rfl
  obtain ⟨u,e,hu,cu,ou⟩ := clauses_read F s hs
  have h : parseCNFStep r = some u := by
    simp only [parseCNFStep,hr,Option.bind_eq_bind,Option.bind]
    rw [e]
    simp [hu]
  change transformedWord r = _
  rw [transformedWord,h]
  simp only [cu,ou,hf,hc,ho,List.length_nil,Nat.zero_add,List.append_nil]
  rfl

theorem reduce_poly : PolyTime StackThreeSAT.reduceWord := by
  apply StackCompile.polyTime_of_stack StackThreeSAT.machine (powerBound 4096 4)
    (PolynomialBound.power 4096 4)
  intro word
  obtain ⟨r,run,out⟩ := StackThreeSAT.machine_runs word
  exact ⟨_,r,Nat.le_refl _,run,out⟩

theorem shorter_poly (M : Machine) (c k : Nat) :
    PolyTime (fun w => SAT.encode (shorter (source M c k w))) := by
  simp only [← stack_chain]
  exact polyTime_comp (f := fun w => SAT.encode (source M c k w))
    (g := StackThreeSAT.reduceWord) reduce_poly (system_poly M c k)

end Bridge.TwoRows
