module

public import ConvexUnfolding.Formula.CNSEncoding
public import Complexity.StackTableauArithmetic
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Literal Elias-gamma serialization by a finite Boolean stack program. Every
division by two is performed by counted unary pops, with no arithmetic oracle.
-/

@[expose] public section

namespace ConvexUnfolding.MachineCounting.Serializer

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (Registers set branch)
open ConvexUnfolding.BinarySource (binaryTail encodeNat)

abbrev Reg := Fin 11
abbrev Store := Registers 10
abbrev input : Reg := 0
abbrev outer : Reg := 1
abbrev inner : Reg := 2
abbrev number : Reg := 3
abbrev maximum : Reg := 4
abbrev quotient : Reg := 5
abbrev zeros : Reg := 6
abbrev token : Reg := 7
abbrev output : Reg := 8
abbrev work : Reg := 9
abbrev scratch : Reg := 10

attribute [simp] input outer inner number maximum quotient zeros token output work scratch

@[simp] theorem set_preserve {k : Nat} (r : Registers k) (a b : Fin (k+1))
    (h : a ≠ b) (xs : Word) : set (set r a xs) b (r b) = set r a xs := by
  have hb : (set r a xs) b = r b := by simp [Ne.symm h]
  rw [← hb]
  exact set_unchanged _ _

theorem replicate_append_bit (n : Nat) (b : Bool) (tail : Word) :
    List.replicate n b ++ b::tail = List.replicate (n+1) b ++ tail := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih]

/-- An exact finite prefix of primitive stack instructions. -/
inductive Steps {k : Nat} {L : Type} (p : Program k L) :
    L → Registers k → Nat → L → Registers k → Prop where
  | refl {q r} : Steps p q r 0 q r
  | next {q r q' r' t last out}
      (hs : StackProgram.step p q r = .inr (q', r'))
      (rest : Steps p q' r' t last out) : Steps p q r (t + 1) last out

theorem Steps.exec {k : Nat} {L : Type} {p : Program k L} {q r t last out s result}
    (h : Steps p q r t last out) (he : Exec p last out s result) :
    Exec p q r (t + s) result := by
  induction h with
  | refl => simpa using he
  | next hs _ ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Exec.next hs (ih he)

theorem Steps.trans {k : Nat} {L : Type} {p : Program k L} {q r t mid middle s last out}
    (h : Steps p q r t mid middle) (he : Steps p mid middle s last out) :
    Steps p q r (t + s) last out := by
  induction h with
  | refl => simpa using he
  | next hs _ ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Steps.next hs (ih he)

/-- The counter is positive on the intended entry. States 7--12 divide it by
two, states 13--14 restore the quotient, and states 4--6 emit leading zeros. -/
def gammaLoop : Program 10 (Fin 15) where
  start := 0
  code q := if q = 0 then .pop number 2 1 1
    else if q = 1 then .peek number 2 3 3
    else if q = 2 then .push token true 4
    else if q = 3 then .push number true 7
    else if q = 4 then .pop zeros 5 6 6
    else if q = 5 then .halt true
    else if q = 6 then .push token false 4
    else if q = 7 then .pop number 8 9 9
    else if q = 8 then .push token false 12
    else if q = 9 then .pop number 10 11 11
    else if q = 10 then .push token true 12
    else if q = 11 then .push quotient true 7
    else if q = 12 then .push zeros false 13
    else if q = 13 then .pop quotient 0 14 14
    else .push number true 13

def gammaDivisionResult (r : Store) (n : Nat) : Store :=
  set (set (set (set r number []) quotient
    (List.replicate (n / 2) true ++ r quotient)) token
    (decide (n % 2 = 1) :: r token)) zeros (false :: r zeros)

theorem gamma_division (n : Nat) (r : Store) (hn : r number = List.replicate n true) :
    Steps gammaLoop 7 r (3 * (n / 2) + n % 2 + 3) 13 (gammaDivisionResult r n) := by
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    cases n with
    | zero =>
      let r₁ := set r number []
      let r₂ := set r₁ token (false :: r token)
      have h1 : StackProgram.step gammaLoop 7 r = .inr (8, r₁) := by
        simp [StackProgram.step, gammaLoop, hn, branch, r₁]
      have h2 : StackProgram.step gammaLoop 8 r₁ = .inr (12, r₂) := by
        simp [StackProgram.step, gammaLoop, r₁, r₂, token, number]
      have h3 : StackProgram.step gammaLoop 12 r₂ = .inr (13, gammaDivisionResult r 0) := by
        simp [StackProgram.step, gammaLoop, gammaDivisionResult, r₂, r₁,
          number, quotient, token, zeros, set_unchanged]
      simpa using Steps.next h1 (Steps.next h2 (Steps.next h3 Steps.refl))
    | succ n =>
      cases n with
      | zero =>
        let r₁ := set r number []
        let r₂ := set r₁ token (true :: r token)
        have h1 : StackProgram.step gammaLoop 7 r = .inr (9, r₁) := by
          simp [StackProgram.step, gammaLoop, hn, branch, r₁]
        have h2 : StackProgram.step gammaLoop 9 r₁ = .inr (10, r₁) := by
          simp [StackProgram.step, gammaLoop, r₁, branch]
        have h3 : StackProgram.step gammaLoop 10 r₁ = .inr (12, r₂) := by
          simp [StackProgram.step, gammaLoop, r₁, r₂, token, number]
        have h4 : StackProgram.step gammaLoop 12 r₂ = .inr (13, gammaDivisionResult r 1) := by
          simp [StackProgram.step, gammaLoop, gammaDivisionResult, r₂, r₁,
            number, quotient, token, zeros, set_unchanged]
        simpa using Steps.next h1 (Steps.next h2 (Steps.next h3 (Steps.next h4 Steps.refl)))
      | succ n =>
        let r₁ := set r number (List.replicate (n+1) true)
        let r₂ := set r number (List.replicate n true)
        let r₃ := set r₂ quotient (true :: r quotient)
        have h1 : StackProgram.step gammaLoop 7 r = .inr (9, r₁) := by
          simp [StackProgram.step, gammaLoop, hn, branch, r₁, List.replicate_succ]
        have h2 : StackProgram.step gammaLoop 9 r₁ = .inr (11, r₂) := by
          simp [StackProgram.step, gammaLoop, branch, r₁, r₂, List.replicate_succ]
        have h3 : StackProgram.step gammaLoop 11 r₂ = .inr (7, r₃) := by
          simp [StackProgram.step, gammaLoop, r₃, r₂, quotient, number]
        have hi := ih n (by omega) r₃ (by simp [r₃, r₂, number, quotient])
        have hout : gammaDivisionResult r₃ n = gammaDivisionResult r (n+1+1) := by
          have hd : (n+1+1)/2 = n/2+1 := by omega
          have hm : (n+1+1)%2 = n%2 := by omega
          funext a
          by_cases hz : a = zeros
          · subst a; simp [gammaDivisionResult,r₃,r₂,number,quotient,zeros]
          · by_cases ht : a = token
            · subst a; simp [gammaDivisionResult,r₃,r₂,hz,hm,number,quotient,token]
            · by_cases hq : a = quotient
              · subst a
                simp [gammaDivisionResult,r₃,r₂,hz,ht,hd,replicate_append_bit]
              · by_cases ha : a = number
                · subst a; simp [gammaDivisionResult,hz,ht,hq]
                · simp [gammaDivisionResult,r₃,r₂,StackMachine.set,hz,ht,hq,ha]
        rw [hout] at hi
        have hh := Steps.next h1 (Steps.next h2 (Steps.next h3 hi))
        have hc : 3*((n+1+1)/2)+(n+1+1)%2+3 = 3*(n/2)+n%2+3+1+1+1 := by omega
        rw [hc]
        exact hh

def gammaRestored (r : Store) : Store :=
  set (set r quotient []) number (List.replicate (r quotient).length true ++ r number)

theorem gamma_restore (n : Nat) (r : Store) (hn : r quotient = List.replicate n true) :
    Steps gammaLoop 13 r (2*n+1) 0 (gammaRestored r) := by
  change r 5 = List.replicate n true at hn
  induction n generalizing r with
  | zero =>
    have hs : StackProgram.step gammaLoop 13 r = .inr (0, set r quotient []) := by
      simp [StackProgram.step, gammaLoop, hn, branch]
    have he : gammaRestored r = set r quotient [] := by
      simp [gammaRestored,hn]
    rw [he]
    exact Steps.next hs Steps.refl
  | succ n ih =>
    let r₁ := set r quotient (List.replicate n true)
    let r₂ := set r₁ number (true :: r number)
    have h1 : StackProgram.step gammaLoop 13 r = .inr (14,r₁) := by
      simp [StackProgram.step,gammaLoop,hn,List.replicate_succ,branch,r₁]
    have h2 : StackProgram.step gammaLoop 14 r₁ = .inr (13,r₂) := by
      simp [StackProgram.step,gammaLoop,r₂,r₁,number,quotient]
    have hi := ih r₂ (by simp [r₂,r₁,number,quotient])
    have he : gammaRestored r₂ = gammaRestored r := by
      funext a
      by_cases ha : a = number
      · subst a
        simp [gammaRestored,r₂,r₁,hn,replicate_append_bit]
      · by_cases hq : a = quotient
        · subst a; simp [gammaRestored,ha]
        · simp [gammaRestored,r₂,r₁,StackMachine.set,ha,hq]
    rw [he] at hi
    simpa [Nat.mul_add,Nat.add_assoc] using Steps.next h1 (Steps.next h2 hi)

theorem gamma_zeros (z : Nat) (r : Store) (hz : r zeros = List.replicate z false) :
    Exec gammaLoop 4 r (2*z+2)
      (true,set (set r zeros []) token (List.replicate z false ++ r token)) := by
  induction z generalizing r with
  | zero =>
    have hs : StackProgram.step gammaLoop 4 r = .inr (5,set r zeros []) := by
      simp [StackProgram.step,gammaLoop,hz,branch]
    have he : set (set r zeros []) token (List.replicate 0 false ++ r token) = set r zeros [] := by
      simp
    rw [he]
    exact Exec.next hs (.halt (by simp [StackProgram.step,gammaLoop]))
  | succ z ih =>
    let r₁ := set r zeros (List.replicate z false)
    let r₂ := set r₁ token (false :: r token)
    have h1 : StackProgram.step gammaLoop 4 r = .inr (6,r₁) := by
      simp [StackProgram.step,gammaLoop,hz,List.replicate_succ,branch,r₁]
    have h2 : StackProgram.step gammaLoop 6 r₁ = .inr (4,r₂) := by
      simp [StackProgram.step,gammaLoop,r₂,r₁,token,zeros]
    have hi := ih r₂ (by simp [r₂,r₁,token,zeros])
    have he : set (set r₂ zeros []) token (List.replicate z false ++ r₂ token) =
        set (set r zeros []) token (List.replicate (z+1) false ++ r token) := by
      funext a
      by_cases ht : a = token
      · subst a; simp [r₂,r₁,replicate_append_bit]
      · by_cases hz : a = zeros
        · subst a; simp [ht]
        · simp [r₂,r₁,StackMachine.set,ht,hz]
    rw [he] at hi
    simpa [Nat.mul_add,Nat.add_assoc] using Exec.next h1 (Exec.next h2 hi)

def gammaResult (r : Store) (n z : Nat) : Store :=
  set (set (set (set r number []) quotient []) zeros []) token
    (List.replicate ((binaryTail n).length+z) false ++ true :: (binaryTail n ++ r token))

theorem gammaLoop_exec (n z : Nat) (hn : 0<n) (r : Store)
    (hnumber : r number = List.replicate n true) (hquotient : r quotient = [])
    (hzeros : r zeros = List.replicate z false) :
    ∃ time, time ≤ 20*n+2*z+5 ∧ Exec gammaLoop 0 r time (true,gammaResult r n z) := by
  change r 3 = List.replicate n true at hnumber
  change r 5 = [] at hquotient
  change r 6 = List.replicate z false at hzeros
  induction n using Nat.strongRecOn generalizing z r with
  | ind n ih =>
    by_cases hs : n≤1
    · have heq : n=1 := by omega
      subst n
      let r₁ := set r number []
      let r₂ := set r₁ token (true::r token)
      have h1 : StackProgram.step gammaLoop 0 r = .inr (1,r₁) := by
        simp [StackProgram.step,gammaLoop,hnumber,branch,r₁]
      have h2 : StackProgram.step gammaLoop 1 r₁ = .inr (2,r₁) := by
        simp [StackProgram.step,gammaLoop,r₁,branch]
      have h3 : StackProgram.step gammaLoop 2 r₁ = .inr (4,r₂) := by
        simp [StackProgram.step,gammaLoop,r₂,r₁,token,number]
      have hz := gamma_zeros z r₂ (by simp [r₂,r₁,zeros,number,token,hzeros])
      have hout : set (set r₂ zeros []) token (List.replicate z false ++ r₂ token) =
          gammaResult r 1 z := by
        funext a
        by_cases ht : a = token
        · subst a; simp [gammaResult,binaryTail,r₂,r₁]
        · by_cases hz : a = zeros
          · subst a; simp [gammaResult,ht]
          · by_cases hq : a = quotient
            · subst a; simp [gammaResult,r₂,r₁,ht,hz,number,token,hquotient]
            · by_cases hn : a = number
              · subst a; simp [gammaResult,r₂,r₁,ht,hz,hq]
              · simp [gammaResult,r₂,r₁,StackMachine.set,ht,hz,hq,hn]
      rw [hout] at hz
      refine ⟨2*z+5,by omega,?_⟩
      simpa [Nat.add_assoc] using Exec.next h1 (Exec.next h2 (Exec.next h3 hz))
    · have hd : n/2<n := Nat.div_lt_self hn (by decide)
      have hp : 0<n/2 := by omega
      let r₁ := set r number (List.replicate (n-1) true)
      have hncons : List.replicate n true = true::List.replicate (n-1) true := by
        have he : n=(n-1)+1 := by omega
        exact (congrArg (fun m=>List.replicate m true) he).trans (List.replicate_succ)
      have hnnonempty : List.replicate (n-1) true = true::List.replicate (n-2) true := by
        have he : n-1=(n-2)+1 := by omega
        exact (congrArg (fun m=>List.replicate m true) he).trans (List.replicate_succ)
      have h1 : StackProgram.step gammaLoop 0 r = .inr (1,r₁) := by
        simp [StackProgram.step,gammaLoop,hnumber,hncons,branch,r₁]
      have h2 : StackProgram.step gammaLoop 1 r₁ = .inr (3,r₁) := by
        simp [StackProgram.step,gammaLoop,r₁,hnnonempty,branch]
      have h3 : StackProgram.step gammaLoop 3 r₁ = .inr (7,r) := by
        have hr : set r number (List.replicate n true) = r := by rw [← hnumber]; exact set_unchanged _ _
        simp [StackProgram.step,gammaLoop,r₁,← hncons,hr]
      let rd := gammaDivisionResult r n
      let rr := gammaRestored rd
      have hdiv := gamma_division n r hnumber
      have hdq : rd quotient = List.replicate (n/2) true := by
        simp [rd,gammaDivisionResult,quotient,token,zeros,hquotient]
      have hrest := gamma_restore (n/2) rd hdq
      have hrn : rr number = List.replicate (n/2) true := by
        simp [rr,gammaRestored,rd,gammaDivisionResult,number,quotient,token,zeros,hquotient]
      have hrq : rr quotient = [] := by simp [rr,gammaRestored,number,quotient]
      have hrz : rr zeros = List.replicate (z+1) false := by
        simp [rr,gammaRestored,rd,gammaDivisionResult,zeros,number,quotient,hzeros,List.replicate_succ]
      obtain ⟨time,ht,he⟩ := ih (n/2) hd (z+1) hp rr hrn hrq hrz
      have hout : gammaResult rr (n/2) (z+1) = gammaResult r n z := by
        have hb : binaryTail n = binaryTail (n/2) ++ [decide (n%2=1)] := by
          rw [binaryTail,ite_eq_right hs]
        funext a
        by_cases ht : a = token
        · subst a
          simp [gammaResult,rr,gammaRestored,rd,gammaDivisionResult,token,number,quotient,zeros,
            hb,List.length_append,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        · by_cases hz : a = zeros
          · subst a; simp [gammaResult,ht]
          · by_cases hq : a = quotient
            · subst a; simp [gammaResult,ht,hz]
            · by_cases hn : a = number
              · subst a; simp [gammaResult,ht,hz,hq]
              · simp [gammaResult,rr,gammaRestored,rd,gammaDivisionResult,StackMachine.set,ht,hz,hq,hn]
      rw [hout] at he
      have hprefix := Steps.next h1 (Steps.next h2 (Steps.next h3 (hdiv.trans hrest)))
      have hfull := hprefix.exec he
      refine ⟨(3*(n/2)+n%2+3+(2*(n/2)+1)+1+1+1)+time,?_,hfull⟩
      omega

/-- Consume a unary natural and prepend its literal gamma(n+1) code. -/
def gamma : Program 10 (Sum Bool (Fin 15)) := seq (push number true) gammaLoop
def gammaEncoding : Encoding (Sum Bool (Fin 15)) := Encoding.bool.sum (Encoding.fin 14)

theorem gamma_exec (n : Nat) (r : Store) (hn : r number = List.replicate n true)
    (hq : r quotient = []) (hz : r zeros = []) :
    ∃ time, time ≤ 20*n+27 ∧
      Exec gamma gamma.start r time
        (true,set (set r number []) token (encodeNat n ++ r token)) := by
  change r 3 = List.replicate n true at hn
  change r 5 = [] at hq
  change r 6 = [] at hz
  let r₁ := set r number (true::r number)
  have hnum : r₁ number = List.replicate (n+1) true := by simp [r₁,hn,List.replicate_succ]
  obtain ⟨time,ht,he⟩ := gammaLoop_exec (n+1) 0 (by omega) r₁ hnum
    (by simp [r₁,number,quotient,hq]) (by simp [r₁,number,zeros,hz])
  have hout : gammaResult r₁ (n+1) 0 = set (set r number []) token (encodeNat n ++ r token) := by
    funext a
    by_cases ht : a = token
    · subst a; simp [gammaResult,encodeNat,r₁,token,number,List.append_assoc]
    · by_cases haz : a = zeros
      · subst a; simp [gammaResult,r₁,ht,hz]
      · by_cases hq' : a = quotient
        · subst a; simp [gammaResult,r₁,ht,haz,hq]
        · by_cases hn' : a = number
          · subst a; simp [gammaResult,r₁,ht,haz,hq']
          · simp [gammaResult,r₁,StackMachine.set,ht,haz,hq',hn']
  rw [hout] at he
  have hfull := exec_seq (push number true) gammaLoop (exec_push number true r) he
  refine ⟨2+time,by omega,?_⟩
  exact hfull

end ConvexUnfolding.MachineCounting.Serializer
