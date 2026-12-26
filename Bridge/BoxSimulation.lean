import Bridge.BoxController

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for the single-cut construction. See LICENSE-Barish."

namespace Bridge.Anchored
open Complexity Complexity.StackCompiler Complexity.StackSimulation

def Finished {k : Nat} (cap : Nat) (source : Bool × StackMachine.Registers k)
    (out : Bool × Tape) : Prop :=
  out.1 = source.1 ∧ Fits cap ((StackEncoding.homeTape source.2).move .right) out.2

theorem simulate (M : StackMachine.Machine) (fuel : Nat)
    (c : StackMachine.Config M) (result : Bool × StackMachine.Registers M.stacks)
    (hrun : StackMachine.run M fuel c = some result) (capacity cap : Nat)
    (room : (M.stacks+1)*(capacity+1)+3 ≤ cap)
    (hroom : Room c.registers fuel capacity) (actual : Tape)
    (hi : Fits cap (StackEncoding.homeTape c.registers) actual) :
    HaltsWithin (compiledController M) (fuel * instructionBudget M capacity)
      ((controlEncoding M).encode (.main c.state)) actual (Finished cap result) := by
  induction fuel generalizing c actual with
  | zero => simp [StackMachine.run] at hrun
  | succ fuel ih =>
    have hlength := StackEncoding.encodeRegisters_length_le c.registers capacity hroom.bound
    have hcost : 4 * (StackEncoding.encodeRegisters c.registers).length + 13 ≤
        instructionBudget M capacity :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 4 hlength) 13
    have margin : (StackEncoding.homeTape c.registers).size + 1 ≤ cap := by
      simp only [StackEncoding.homeTape,Tape.size,List.length_cons,List.length_nil]
      omega
    cases hc : M.code c.state with
    | halt b =>
      have he : (b, c.registers) = result := by simpa [StackMachine.run, hc] using hrun
      rw [← he]
      have hh := box_halt M c.state b hc (StackEncoding.homeTape c.registers)
        actual hi (by simp)
      have hh' := hh.post (fun out hout => show Finished cap (b, c.registers) out from
        hout)
      apply hh'.mono
      rw [Nat.succ_mul fuel (instructionBudget M capacity)]
      omega
    | goto next =>
      simp only [StackMachine.run, hc] at hrun
      have hn := ih ⟨next, c.registers⟩ hrun hroom.next actual hi
      have hh := controller_goto M c.state next hc actual
        (by rw [← hi.read]; simp) (fuel * instructionBudget M capacity) _ hn
      apply hh.mono
      rw [Nat.succ_mul fuel (instructionBudget M capacity)]
      omega
    | push k b next =>
      simp only [StackMachine.run, hc] at hrun
      have hsplit := encodeRegisters_split_length c.registers k
      have hin : Fits cap (regionTape (StackEncoding.before c.registers k)
          (StackEncoding.suffix c.registers k)) actual := by
        rw [← homeTape_region]
        exact hi
      have hn : ∀ t, Fits cap (regionTape (StackEncoding.before c.registers k)
          (.bit b :: StackEncoding.suffix c.registers k)) t →
          HaltsWithin (compiledController M) (fuel * instructionBudget M capacity)
            ((controlEncoding M).encode (.main next)) t (Finished cap result) := by
        intro t ht
        apply ih ⟨next, StackMachine.set c.registers k (b :: c.registers k)⟩
          hrun (hroom.push k b) t
        rw [homeTape_set_region]
        simpa only [List.map_cons, List.cons_append, StackEncoding.suffix] using ht
      have hh := box_push M c.state next k b hc (StackEncoding.before c.registers k)
        (StackEncoding.before_length ..) (StackEncoding.suffix c.registers k)
        (StackEncoding.suffix_nonblank c.registers k) (StackEncoding.suffix_ne_nil c.registers k)
        actual hin (by rw [← homeTape_region]; exact margin) (fuel * instructionBudget M capacity) _ hn
      apply hh.mono
      rw [Nat.succ_mul fuel (instructionBudget M capacity)]
      omega
    | peek k e z o =>
      simp only [StackMachine.run, hc] at hrun
      have hsplit := encodeRegisters_split_length c.registers k
      obtain ⟨head, rest, hs⟩ : ∃ head rest,
          StackEncoding.suffix c.registers k = head :: rest := by
        cases hs : StackEncoding.suffix c.registers k with
        | nil => exact False.elim (StackEncoding.suffix_ne_nil c.registers k hs)
        | cons a xs => exact ⟨a, xs, rfl⟩
      have hhhead : head ≠ .blank :=
        StackEncoding.suffix_nonblank c.registers k head (by simp [hs])
      have hb : readBranch head e z o = StackMachine.branch (c.registers k) e z o := by
        simpa [hs] using readBranch_suffix c.registers k e z o
      have hin : Fits cap (regionTape (StackEncoding.before c.registers k) (head :: rest)) actual := by
        rw [← hs, ← homeTape_region]
        exact hi
      have hn : ∀ t, Fits cap (regionTape (StackEncoding.before c.registers k) (head :: rest)) t →
          HaltsWithin (compiledController M) (fuel * instructionBudget M capacity)
            ((controlEncoding M).encode (.main (readBranch head e z o))) t (Finished cap result) := by
        intro t ht
        rw [hb]
        apply ih ⟨StackMachine.branch (c.registers k) e z o, c.registers⟩ hrun hroom.next t
        rw [homeTape_region c.registers k, hs]
        exact ht
      have hh := box_peek M c.state e z o k hc (StackEncoding.before c.registers k)
        (StackEncoding.before_length ..) head rest hhhead actual hin (by rw [← hs, ← homeTape_region]; exact margin)
        (fuel * instructionBudget M capacity) _ hn
      apply hh.mono
      rw [Nat.succ_mul fuel (instructionBudget M capacity)]
      omega
    | pop k e z o =>
      simp only [StackMachine.run, hc] at hrun
      have hsplit := encodeRegisters_split_length c.registers k
      cases hx : c.registers k with
      | nil =>
        have hset : StackMachine.set c.registers k [] = c.registers := by
          rw [← hx]
          exact set_current c.registers k
        have hr : StackMachine.run M fuel ⟨e, c.registers⟩ = some result := by
          simpa only [hx, StackMachine.branch, List.tail_nil, hset] using hrun
        obtain ⟨rest, htail⟩ := StackEncoding.tail_eq_cons c.registers k
        have hs : StackEncoding.suffix c.registers k = .sep :: rest := by
          simp [StackEncoding.suffix, hx, htail]
        have hin : Fits cap (regionTape (StackEncoding.before c.registers k) (.sep :: rest)) actual := by
          rw [← hs, ← homeTape_region]
          exact hi
        have hn : ∀ t, Fits cap (regionTape (StackEncoding.before c.registers k) (.sep :: rest)) t →
            HaltsWithin (compiledController M) (fuel * instructionBudget M capacity)
              ((controlEncoding M).encode (.main e)) t (Finished cap result) := by
          intro t ht
          apply ih ⟨e, c.registers⟩ hr hroom.next t
          rw [homeTape_region c.registers k, hs]
          exact ht
        have hh := box_pop_empty M c.state e z o k hc (StackEncoding.before c.registers k)
          (StackEncoding.before_length ..) rest actual hin (by rw [← hs, ← homeTape_region]; exact margin) (fuel * instructionBudget M capacity) _ hn
        apply hh.mono
        rw [Nat.succ_mul fuel (instructionBudget M capacity)]
        omega
      | cons b rest =>
        let remaining := rest.map Symbol.bit ++ StackEncoding.tail c.registers k
        have hs : StackEncoding.suffix c.registers k = .bit b :: remaining := by
          simp only [StackEncoding.suffix, hx, List.map_cons, List.cons_append, remaining]
        have hr : StackMachine.run M fuel
            ⟨if b then o else z, StackMachine.set c.registers k rest⟩ = some result := by
          cases b <;> simpa only [hx, StackMachine.branch, List.tail_cons, Bool.false_eq_true,
            ↓reduceIte] using hrun
        have hroom' : Room (StackMachine.set c.registers k rest) fuel capacity := by
          simpa only [hx, List.tail_cons] using hroom.pop k
        have hremaining : ∀ a ∈ remaining, a ≠ .blank := by
          intro a ha
          exact StackEncoding.suffix_nonblank c.registers k a (by simp [hs, ha])
        have hin : Fits cap (regionTape (StackEncoding.before c.registers k) (.bit b :: remaining)) actual := by
          rw [← hs, ← homeTape_region]
          exact hi
        have hn : ∀ t, Fits cap (regionTape (StackEncoding.before c.registers k) remaining) t →
            HaltsWithin (compiledController M) (fuel * instructionBudget M capacity)
              ((controlEncoding M).encode (.main (if b then o else z))) t (Finished cap result) := by
          intro t ht
          apply ih ⟨if b then o else z, StackMachine.set c.registers k rest⟩ hr hroom' t
          rw [homeTape_set_region]
          exact ht
        have hh := box_pop_bit M c.state e z o k hc (StackEncoding.before c.registers k)
          (StackEncoding.before_length ..) b remaining hremaining actual hin (by rw [← hs, ← homeTape_region]; exact margin)
          (fuel * instructionBudget M capacity) _ hn
        apply hh.mono
        have hslen : (StackEncoding.suffix c.registers k).length = remaining.length + 1 := by
          rw [hs]
          rfl
        rw [Nat.succ_mul fuel (instructionBudget M capacity)]
        omega

end Bridge.Anchored
