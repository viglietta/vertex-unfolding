import VertexDecision.TrialCost

namespace VertexDecision.DiskSection.Alg.Network

open Cap Cap.Links

variable {D E : Type} [DecidableEq D] [DecidableEq E]
variable (N : Network D E)

omit [DecidableEq D] [DecidableEq E] in
theorem ends_length : N.ends.length = 2*N.edges.length := by
  unfold ends
  induction N.edges with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
    omega

def stepCharge (r : List D) :=
  charge N.nodes (fun _ => r.length + 1 + charge N.ends (fun _ => r.length + 8))

def searchCharge (u : End E) : ℕ → ℕ
  | 0 => 1
  | k+1 => searchCharge u k + N.stepCharge (N.flood u k)

def depthCharge :=
  charge N.ends (fun u => 2*N.searchCharge u N.nodes.length + 3*(N.zone u).length+10)

def stepBudget (n e : ℕ) := n*(n+1+2*e*(n+8))
def searchBudget (n e : ℕ) := 1+n*stepBudget n e
def depthBudget (n e : ℕ) := 2*e*(2*searchBudget n e+3*n+10)

theorem size (u : End E) (k : ℕ) (h : N.Complete) :
    (N.flood u k).length ≤ N.nodes.length := by
  cases k with
  | zero => exact List.length_pos_of_mem (h.all (N.atEnd u))
  | succ k => exact List.length_filter_le _ _

omit [DecidableEq D] [DecidableEq E] in
theorem step_bound (r : List D) (s : r.length ≤ N.nodes.length) :
    N.stepCharge r ≤ stepBudget N.nodes.length N.edges.length := by
  apply charge_le
  intro d _
  apply Nat.add_le_add (Nat.succ_le_succ s)
  rw [← N.ends_length]
  exact charge_le _ _ _ fun _ _ => Nat.add_le_add_right s _

theorem search_bound (u : End E) (h : N.Complete) (k : ℕ) :
    N.searchCharge u k ≤ 1+k*stepBudget N.nodes.length N.edges.length := by
  induction k with
  | zero => simp [searchCharge]
  | succ k ih =>
    rw [searchCharge,Nat.succ_mul,← Nat.add_assoc]
    exact Nat.add_le_add ih (N.step_bound _ (N.size u k h))

theorem depth_bound (h : N.Complete) :
    N.depthCharge ≤ depthBudget N.nodes.length N.edges.length := by
  unfold depthBudget
  rw [← N.ends_length]
  apply charge_le
  intro u _
  have t := N.search_bound u h N.nodes.length
  have b := N.size u N.nodes.length h
  unfold searchBudget zone
  omega

end VertexDecision.DiskSection.Alg.Network
