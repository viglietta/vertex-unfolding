module

public import ConvexUnfolding.Machines.GammaLift
public import Complexity.StackPair
public import ConvexUnfolding.Formula.CNSCounting

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Shared register layout for the complete CNS counting verifier.
-/

@[expose] public section
namespace ConvexUnfolding.CNSVerifier.Full

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (Registers set)

abbrev Reg := Fin 13
abbrev Store := Registers 12
abbrev source : Reg := 0
abbrev certificate : Reg := 1
abbrev outer : Reg := 2
abbrev inner : Reg := 3
abbrev work : Reg := 4
abbrev scratch : Reg := 5
abbrev flag : Reg := 6
abbrev global : Reg := 7
abbrev zeroCounter : Reg := 8
abbrev value : Reg := 9
abbrev budget : Reg := 10
abbrev temporary : Reg := 11
abbrev carry : Reg := 12

attribute [simp] source certificate outer inner work scratch flag global zeroCounter value budget temporary carry

def gammaEmbedding (i : Fin 6) : Reg :=
  if i=0 then 0 else ⟨i.val+7,by have hi:=i.isLt; omega⟩

theorem gammaEmbedding_injective : Function.Injective gammaEmbedding := by
  intro i j he
  have hi:=i.isLt
  have hj:=j.isLt
  have hh:=congrArg Fin.val he
  by_cases hi0 : i=0 <;> by_cases hj0 : j=0
  · exact hi0.trans hj0.symm
  · simp [gammaEmbedding,hi0,hj0] at hh
  · simp [gammaEmbedding,hi0,hj0] at hh
  · apply Fin.ext
    simp only [gammaEmbedding,ite_eq_right hi0,ite_eq_right hj0] at hh
    omega

def pairEmbedding (i : Fin 7) : Reg := ⟨i.val,by have hi:=i.isLt; omega⟩

theorem pairEmbedding_injective : Function.Injective pairEmbedding := by
  intro i j he
  apply Fin.ext
  exact congrArg (fun a : Reg=>a.val) he

structure Clean (r : Store) : Prop where
  work_nil : r work=[]
  scratch_nil : r scratch=[]
  zero_nil : r zeroCounter=[]
  value_nil : r value=[]
  temporary_nil : r temporary=[]
  carry_nil : r carry=[]

end ConvexUnfolding.CNSVerifier.Full
