module

public import ConvexUnfolding.Machines.GammaNat

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

The declared CNS variable bound is accumulated by an actual unary maximum
program, preserving each parsed literal index until its gamma serialization.
-/

@[expose] public section
namespace ConvexUnfolding.MachineCounting.Serializer

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (Registers set branch)

def maxLoop : Program 10 (Fin 10) where
  start := 0
  code q := if q = 0 then .pop work 4 1 1
    else if q = 1 then .pop maximum 2 3 3
    else if q = 2 then .push maximum true 8
    else if q = 3 then .push scratch true 0
    else if q = 4 then .pop scratch 7 6 6
    else if q = 6 then .push maximum true 4
    else if q = 7 then .halt true
    else if q = 8 then .pop work 4 9 9
    else .push maximum true 8

theorem max_restore (z m : Nat) (r : Store)
    (hz : r scratch = List.replicate z true)
    (hm : r maximum = List.replicate m true) :
    Exec maxLoop 4 r (2*z+2)
      (true,set (set r scratch []) maximum (List.replicate (z+m) true)) := by
  change r 10 = List.replicate z true at hz
  change r 4 = List.replicate m true at hm
  induction z generalizing m r with
  | zero =>
    have hs : StackProgram.step maxLoop 4 r = .inr (7,set r scratch []) := by
      simp [StackProgram.step,maxLoop,hz,branch]
    have hout : set (set r scratch []) maximum (List.replicate (0+m) true) = set r scratch [] := by
      simp [← hm]
    rw [hout]
    exact Exec.next hs (.halt (by simp [StackProgram.step,maxLoop]))
  | succ z ih =>
    let r₁ := set r scratch (List.replicate z true)
    let r₂ := set r₁ maximum (List.replicate (m+1) true)
    have h1 : StackProgram.step maxLoop 4 r = .inr (6,r₁) := by
      simp [StackProgram.step,maxLoop,hz,List.replicate_succ,branch,r₁]
    have h2 : StackProgram.step maxLoop 6 r₁ = .inr (4,r₂) := by
      simp [StackProgram.step,maxLoop,r₂,r₁,hm,List.replicate_succ]
    have hi := ih (m+1) r₂ (by simp [r₂,r₁]) (by simp [r₂])
    have hout : set (set r₂ scratch []) maximum (List.replicate (z+(m+1)) true) =
        set (set r scratch []) maximum (List.replicate (z+1+m) true) := by
      funext a
      by_cases hm' : a = maximum
      · subst a; simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      · by_cases hs : a = scratch
        · subst a; simp [hm']
        · simp [r₂,r₁,StackMachine.set,hm',hs]
    rw [hout] at hi
    simpa [Nat.mul_add,Nat.add_assoc] using Exec.next h1 (Exec.next h2 hi)

theorem max_transfer (n m : Nat) (r : Store)
    (hn : r work = List.replicate n true)
    (hm : r maximum = List.replicate m true) :
    Steps maxLoop 8 r (2*n+1) 4
      (set (set r work []) maximum (List.replicate (n+m) true)) := by
  change r 9 = List.replicate n true at hn
  change r 4 = List.replicate m true at hm
  induction n generalizing m r with
  | zero =>
    have hs : StackProgram.step maxLoop 8 r = .inr (4,set r work []) := by
      simp [StackProgram.step,maxLoop,hn,branch]
    have hout : set (set r work []) maximum (List.replicate (0+m) true) = set r work [] := by
      simp [← hm]
    rw [hout]
    exact Steps.next hs Steps.refl
  | succ n ih =>
    let r₁ := set r work (List.replicate n true)
    let r₂ := set r₁ maximum (List.replicate (m+1) true)
    have h1 : StackProgram.step maxLoop 8 r = .inr (9,r₁) := by
      simp [StackProgram.step,maxLoop,hn,List.replicate_succ,branch,r₁]
    have h2 : StackProgram.step maxLoop 9 r₁ = .inr (8,r₂) := by
      simp [StackProgram.step,maxLoop,r₂,r₁,hm,List.replicate_succ]
    have hi := ih (m+1) r₂ (by simp [r₂,r₁]) (by simp [r₂])
    have hout : set (set r₂ work []) maximum (List.replicate (n+(m+1)) true) =
        set (set r work []) maximum (List.replicate (n+1+m) true) := by
      funext a
      by_cases hm' : a = maximum
      · subst a; simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      · by_cases hs : a = work
        · subst a; simp [hm']
        · simp [r₂,r₁,StackMachine.set,hm',hs]
    rw [hout] at hi
    simpa [Nat.mul_add,Nat.add_assoc] using Steps.next h1 (Steps.next h2 hi)

def maxResult (r : Store) (n m z : Nat) : Store :=
  set (set (set r work []) scratch []) maximum (List.replicate (max n m+z) true)

theorem maxLoop_exec (n m z : Nat) (r : Store)
    (hn : r work = List.replicate n true)
    (hm : r maximum = List.replicate m true)
    (hz : r scratch = List.replicate z true) :
    ∃ time, time ≤ 5*(n+m+z)+9 ∧ Exec maxLoop 0 r time (true,maxResult r n m z) := by
  change r 9 = List.replicate n true at hn
  change r 4 = List.replicate m true at hm
  change r 10 = List.replicate z true at hz
  induction n generalizing m z r with
  | zero =>
    let r₁ := set r work []
    have h1 : StackProgram.step maxLoop 0 r = .inr (4,r₁) := by
      simp [StackProgram.step,maxLoop,hn,branch,r₁]
    have he := max_restore z m r₁ (by simp [r₁,hz]) (by simp [r₁,hm])
    have hout : set (set r₁ scratch []) maximum (List.replicate (z+m) true) = maxResult r 0 m z := by
      simp [maxResult,r₁,Nat.add_comm]
    rw [hout] at he
    exact ⟨2*z+3,by omega,by simpa [Nat.add_assoc] using Exec.next h1 he⟩
  | succ n ih =>
    cases m with
    | zero =>
      let r₁ := set r work (List.replicate n true)
      let r₂ := set r₁ maximum []
      let r₃ := set r₂ maximum [true]
      let r₄ := set (set r₃ work []) maximum (List.replicate (n+1) true)
      have h1 : StackProgram.step maxLoop 0 r = .inr (1,r₁) := by
        simp [StackProgram.step,maxLoop,hn,List.replicate_succ,branch,r₁]
      have h2 : StackProgram.step maxLoop 1 r₁ = .inr (2,r₂) := by
        simp [StackProgram.step,maxLoop,r₁,r₂,hm,branch]
      have h3 : StackProgram.step maxLoop 2 r₂ = .inr (8,r₃) := by
        simp [StackProgram.step,maxLoop,r₂,r₃]
      have ht := max_transfer n 1 r₃ (by simp [r₃,r₂,r₁]) (by simp [r₃])
      have he := max_restore z (n+1) r₄ (by simp [r₄,r₃,r₂,r₁,hz]) (by simp [r₄])
      have hout : set (set r₄ scratch []) maximum (List.replicate (z+(n+1)) true) =
          maxResult r (n+1) 0 z := by
        funext a
        by_cases hmax : a = maximum
        · subst a; simp [maxResult,Nat.add_comm]
        · by_cases hs : a = scratch
          · subst a; simp [maxResult,hmax]
          · by_cases hw : a = work
            · subst a; simp [maxResult,r₄,hmax,hs]
            · simp [maxResult,r₄,r₃,r₂,r₁,StackMachine.set,hmax,hs,hw]
      rw [hout] at he
      have hall := Exec.next h1 (Exec.next h2 (Exec.next h3 (ht.exec he)))
      have htime : 2*n+1+(2*z+2)+1+1+1 = 2*n+2*z+6 := by omega
      rw [htime] at hall
      exact ⟨2*n+2*z+6,by omega,hall⟩
    | succ m =>
      let r₁ := set r work (List.replicate n true)
      let r₂ := set r₁ maximum (List.replicate m true)
      let r₃ := set r₂ scratch (List.replicate (z+1) true)
      have h1 : StackProgram.step maxLoop 0 r = .inr (1,r₁) := by
        simp [StackProgram.step,maxLoop,hn,List.replicate_succ,branch,r₁]
      have h2 : StackProgram.step maxLoop 1 r₁ = .inr (3,r₂) := by
        simp [StackProgram.step,maxLoop,r₁,r₂,hm,List.replicate_succ,branch]
      have h3 : StackProgram.step maxLoop 3 r₂ = .inr (0,r₃) := by
        simp [StackProgram.step,maxLoop,r₂,r₁,r₃,hz,List.replicate_succ]
      obtain ⟨time,ht,he⟩ := ih m (z+1) r₃
        (by simp [r₃,r₂,r₁]) (by simp [r₃,r₂]) (by simp [r₃])
      have hout : maxResult r₃ n m (z+1) = maxResult r (n+1) (m+1) z := by
        funext a
        by_cases hmax : a = maximum
        · subst a
          simp only [maxResult,StackMachine.set_same]
          have heq : max n m+(z+1) = max (n+1) (m+1)+z := by omega
          rw [heq]
        · by_cases hs : a = scratch
          · subst a; simp [maxResult,hmax]
          · by_cases hw : a = work
            · subst a; simp [maxResult,hmax,hs]
            · simp [maxResult,r₃,r₂,r₁,StackMachine.set,hmax,hs,hw]
      rw [hout] at he
      exact ⟨time+3,by omega,by simpa [Nat.add_assoc] using Exec.next h1 (Exec.next h2 (Exec.next h3 he))⟩

abbrev UpdateMaxLabel := Sum (Sum Bool (Sum (Fin 4) (Fin 6))) (Sum Bool (Fin 10))
def updateMax : Program 10 UpdateMaxLabel :=
  seq (copy number work scratch) (seq (push work true) maxLoop)
def updateMaxEncoding : Encoding UpdateMaxLabel :=
  copyMapEncoding.sum (Encoding.bool.sum (Encoding.fin 9))

theorem updateMax_exec (n m : Nat) (r : Store)
    (hn : r number = List.replicate n true)
    (hm : r maximum = List.replicate m true) (hs : r scratch = []) :
    ∃ time, time ≤ (r work).length+10*n+5*m+22 ∧
      Exec updateMax updateMax.start r time
        (true,set (set r work []) maximum (List.replicate (max (n+1) m) true)) := by
  change r 3 = List.replicate n true at hn
  change r 4 = List.replicate m true at hm
  change r 10 = [] at hs
  let r₁ := set r work (r number)
  let r₂ := set r₁ work (true::r₁ work)
  have hc := exec_copy number work scratch (by decide) (by decide) (by decide) r hs
  have hp := exec_push work true r₁
  obtain ⟨time,ht,he⟩ := maxLoop_exec (n+1) m 0 r₂
    (by simp [r₂,r₁,hn,List.replicate_succ]) (by simp [r₂,r₁,hm]) (by simp [r₂,r₁,hs])
  have hout : maxResult r₂ (n+1) m 0 =
      set (set r work []) maximum (List.replicate (max (n+1) m) true) := by
    funext a
    by_cases hmax : a = maximum
    · subst a; simp [maxResult]
    · by_cases hsc : a = scratch
      · subst a; simp [maxResult,r₂,r₁,hs]
      · by_cases hw : a = work
        · subst a; simp [maxResult]
        · simp [maxResult,r₂,r₁,StackMachine.set,hmax,hsc,hw]
  rw [hout] at he
  have hall := exec_seq (copy number work scratch) (seq (push work true) maxLoop) hc
    (exec_seq (push work true) maxLoop hp he)
  refine ⟨(r work).length+5*(r number).length+6+(2+time),?_,hall⟩
  simp only [hn,List.length_replicate]
  omega

end ConvexUnfolding.MachineCounting.Serializer
