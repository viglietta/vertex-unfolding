module
public import Init
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Equality in the edge-count bounds for the thirteen guards and three baselines

If the accepted tree uses the available total number of edges, each local
forest count attains its own upper bound. All counts are natural numbers.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.Saturation

theorem sum_le_capacity (ns : List Nat) (k : Nat) (h : ∀ n ∈ ns, n ≤ k) :
    ns.sum ≤ ns.length*k := by
  induction ns with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun n hn => h n (by simp [hn]))
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem each_eq_of_sum_eq_capacity (ns : List Nat) (k : Nat) (h : ∀ n ∈ ns, n ≤ k)
    (he : ns.sum=ns.length*k) : ∀ n ∈ ns, n=k := by
  induction ns with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hb : ∀ n ∈ l, n≤k := fun n hn => h n (by simp [hn])
    have hl := sum_le_capacity l k hb
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul] at he
    intro n hn
    rcases List.mem_cons.mp hn with rfl|hn
    · omega
    · exact ih hb (by omega) n hn

/-- Arithmetic consequence of the full tree count once the induced forest bounds hold. -/
theorem edge_saturation (N source required : Nat) (guards baselines : List Nat)
    (hgs : guards.length=13) (hbs : baselines.length=3)
    (hsource : source≤2*N) (hrequired : required≤36)
    (hguard : ∀ n ∈ guards, n≤135) (hbaseline : ∀ n ∈ baselines, n≤2)
    (htree : source + required + guards.sum + baselines.sum = 2*N+1797) :
    source=2*N ∧ required=36 ∧ (∀ n ∈ guards, n=135) ∧
      (∀ n ∈ baselines, n=2) := by
  have hg := sum_le_capacity guards 135 hguard
  have hb := sum_le_capacity baselines 2 hbaseline
  rw [hgs] at hg
  rw [hbs] at hb
  refine ⟨by omega,by omega,each_eq_of_sum_eq_capacity guards 135 hguard ?_,
    each_eq_of_sum_eq_capacity baselines 2 hbaseline ?_⟩
  · rw [hgs]; omega
  · rw [hbs]; omega

#print axioms edge_saturation
end ConvexUnfolding.SectionK.Saturation
