import VertexDecision.FrameRecoverScan
import Mathlib.Dynamics.PeriodicPts.Lemmas

namespace VertexDecision.FrameRecover
open Function

variable {F : Type} [DecidableEq F] (fs : Index F) {next : F → F} {base x : F}

def number (next : F → F) (base x : F) :=
  ((List.range fs.entries.length).find? (fun i => decide (next^[i] base = x))).getD fs.entries.length

def Reached (next : F → F) (base x : F) := ∃ n, next^[n] base = x

omit [DecidableEq F] in
theorem Reached.forward (q : Reached next base x) : Reached next base (next x) := by
  obtain ⟨n,rfl⟩ := q
  exact ⟨n+1,iterate_succ_apply' _ _ _⟩

variable [Fintype F] (h : Injective next)
include h

omit [DecidableEq F] in
theorem Reached.backward (q : Reached next base (next x)) : Reached next base x := by
  obtain ⟨n,p⟩ := q
  cases n with
  | succ n =>
    rw [iterate_succ_apply'] at p
    exact ⟨n,h p⟩
  | zero =>
    change base = next x at p
    obtain ⟨k,hk,e⟩ := h.mem_periodicPts x
    cases k with
    | zero => exact (Nat.lt_irrefl _ hk).elim
    | succ k =>
      rw [p]
      exact ⟨k,e⟩

theorem number_spec (q : Reached next base x) :
    number fs next base x < fs.entries.length ∧
    next^[number fs next base x] base = x ∧
    ∀ i, next^[i] base = x → number fs next base x ≤ i := by
  obtain ⟨k,rfl⟩ := q
  have all : fs.entries.toFinset = Finset.univ := by ext; simp [Index.all]
  have card := List.toFinset_card_le fs.entries
  rw [all,Finset.card_univ] at card
  have small : k % minimalPeriod next base < fs.entries.length := by
    have p := minimalPeriod_pos_of_mem_periodicPts (h.mem_periodicPts base)
    exact (Nat.mod_lt _ p).trans_le (minimalPeriod_le_card.trans card)
  unfold number
  cases e : (List.range fs.entries.length).find? (fun i => decide (next^[i] base = next^[k] base)) with
  | none =>
    exact (List.find?_eq_none.mp e _ (List.mem_range.mpr small)
      (decide_eq_true iterate_mod_minimalPeriod_eq)).elim
  | some n =>
    obtain ⟨ok,i,lt,j,p⟩ := List.find?_eq_some_iff_getElem.mp e
    rw [List.getElem_range] at j
    subst i
    rw [List.length_range] at lt
    refine ⟨lt,of_decide_eq_true ok,fun i eq => ?_⟩
    by_contra! bad
    exact (by simpa [eq] using p i bad : False)

theorem number_next (q : Reached next base x) :
    number fs next base (next x) = 0 ∨ number fs next base (next x) = number fs next base x + 1 := by
  obtain ⟨_,t,m⟩ := number_spec fs h q
  obtain ⟨_,u,n⟩ := number_spec fs h q.forward
  have b := n (number fs next base x + 1) (by rw [iterate_succ_apply',t])
  cases e : number fs next base (next x) with
  | zero => exact .inl rfl
  | succ k =>
    rw [e,iterate_succ_apply'] at u
    have j := m k (h u)
    right
    omega

end VertexDecision.FrameRecover
