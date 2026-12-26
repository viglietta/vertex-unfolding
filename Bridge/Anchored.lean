import Bridge.TapePeak
import Complexity.StackCompile

namespace Bridge.Anchored
open Complexity

structure Fits (cap : Nat) (x t : Tape) : Prop where
  equiv : x.Equivalent t
  aligned : x.left.length = t.left.length
  size : t.size ≤ cap

variable {cap : Nat} {x y t : Tape}

theorem Fits.read (h : Fits cap x t) : x.read = t.read := h.equiv.read

def stride (x : Tape) (a : Symbol) (d : Move) := (x.write a).move d

theorem height (x : Tape) (a : Symbol) (d : Move) :
    (stride x a d).left.length =
      match d with
      | .stay => x.left.length
      | .right => x.left.length+1
      | .left => x.left.length-1 := by
  obtain ⟨l,r⟩ := x
  cases d <;> cases l <;> rfl

theorem prev (a : Symbol) (d : Move)
    (gap : (stride x a d).left.length < (stride y a d).left.length) :
    x.left.length < y.left.length ∧ (d = .left → 0 < x.left.length ∨ 1 < y.left.length) := by
  rw [height,height] at gap
  cases d <;> simp_all <;> omega

theorem advance (a : Symbol) (d : Move) (aligned : x.left.length = t.left.length)
    (safe : d = .left → 0 < x.left.length) :
    (stride t a d).size ≤ max t.size (stride x a d).size := by
  obtain ⟨l,r⟩ := x
  obtain ⟨p,q⟩ := t
  cases d <;> cases l <;> cases p <;>
    simp [stride,Tape.write,Tape.move,Tape.size] at * <;> omega

def extra (x : Tape) := x.pad 1 0

theorem shadow {D : Machine} {fuel : Nat} {q : Fin (D.states+1)} {b : Bool} {u v : Tape}
    (tr : run D fuel ⟨q,x⟩ = some (b,u))
    (other : run D fuel ⟨q,y⟩ = some (b,v))
    (same : x.Equivalent y)
    (close : y.left.length ≤ x.left.length + 1)
    (gap : u.left.length < v.left.length)
    (bounded : u.size ≤ cap) (fit : Fits cap x t) :
    x.left.length < y.left.length ∧
    ∃ z, run D fuel ⟨q,t⟩ = some (b,z) ∧ Fits cap u z := by
  induction fuel generalizing q x y t cap with
  | zero => simp [run] at tr
  | succ n ih =>
    rw [run] at tr other ⊢
    rw [← same.read] at other
    rw [← fit.read]
    cases cmd : D.code q x.read with
    | halt c =>
      simp only [cmd,Option.some.injEq,Prod.mk.injEq] at tr other
      obtain ⟨rfl,rfl⟩ := tr
      obtain ⟨_,rfl⟩ := other
      exact ⟨gap,t,rfl,fit⟩
    | step a d next =>
      rw [cmd] at tr other
      change run D n ⟨next,stride x a d⟩ = some (b,u) at tr
      change run D n ⟨next,stride y a d⟩ = some (b,v) at other
      have close' : (stride y a d).left.length ≤ (stride x a d).left.length + 1 := by
        rw [height,height]
        cases d <;> simp <;> omega
      have aligned : (stride x a d).left.length = (stride t a d).left.length := by
        rw [height,height,fit.aligned]
      have equiv := (fit.equiv.write a).move d
      have ext := (same.write a).move d
      have h := ih tr other ext close' (Nat.le_max_left cap (stride t a d).size |>
        Nat.le_trans bounded) (show Fits (max cap (stride t a d).size) (stride x a d)
          (stride t a d) from ⟨equiv,aligned,Nat.le_max_right ..⟩)
      have back := prev a d h.1
      have safe : d = .left → 0 < x.left.length := by
        intro e
        have := back.2 e
        omega
      have mono := TapeSpace.evolve_mono D (.running ⟨next,stride x a d⟩) (Nat.zero_le n)
      rw [(evolve_running_halted_iff D n _ b u).mpr tr] at mono
      change (stride x a d).size ≤ u.size at mono
      have le := Nat.le_trans (advance a d fit.aligned safe)
        (Nat.max_le.mpr ⟨fit.size,Nat.le_trans mono bounded⟩)
      obtain ⟨z,ok,post⟩ := h.2
      rw [Nat.max_eq_left le] at post
      exact ⟨back.1,z,ok,post⟩

theorem transfer {D : Machine} {fuel : Nat} {q : Fin (D.states+1)} {b : Bool} {u : Tape}
    (tr : run D fuel ⟨q,x⟩ = some (b,u))
    (other : run D fuel ⟨q,extra x⟩ = some (b,extra u))
    (bound : u.size ≤ cap) (fit : Fits cap x t) :
    ∃ z, run D fuel ⟨q,t⟩ = some (b,z) ∧ Fits cap u z := by
  exact (shadow tr other (x.pad_equivalent 1 0).symm
    (by simp [extra,Tape.pad]) (by simp [extra,Tape.pad]) bound fit).2

end Bridge.Anchored
