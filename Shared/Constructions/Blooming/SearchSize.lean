import Blooming.SearchReal
import Blooming.FiniteImports

namespace Bloom.Search
variable {n : Nat}

def nodes : Term n → Nat
  | .zero | .one | .var _ | .param _ => 1
  | .add a b | .sub a b | .mul a b => 1 + nodes a + nodes b

def cost (xs : Block n) := (xs.map (fun a => 1 + nodes a.lhs + nodes a.rhs)).sum
def symbols (qs : List (Block n)) := (qs.map (fun b => 1 + cost b)).sum

theorem key_count (n : Nat) : Fintype.card (Key n) = 1 + 13*(n+1) := by
  simp [Key,Face]
  ring

theorem param_count (n : Nat) : Fintype.card (Param n) = 7*n+4 := by
  simp [Param,Face]
  ring

theorem cost_cat (a b : Block n) : cost (a ++ b) = cost a + cost b := by simp [cost]

theorem cost_all {m : Nat} (b : Fin m → Block n) (k : Nat)
    (h : ∀ i, cost (b i) ≤ k) : cost (every b) ≤ m*k := by
  suffices ∀ xs : List (Fin m), cost (xs.flatMap b) ≤ xs.length*k by
    simpa only [every,List.length_finRange] using this (List.finRange m)
  intro xs
  induction xs with
  | nil => simp [cost]
  | cons x xs ih =>
    rw [List.flatMap_cons,cost_cat,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h x)

theorem setting_cost (s : Pose n) (i : Fin n) (b : Bool) (j : Fin n) :
    nodes (setting s i b j) ≤ 3 := by
  unfold setting
  split <;> split <;> simp [nodes,clock]

theorem cost_hinge (tr : Tree n) (s : Pose n) (i : Fin n) (b l : Bool) (j : Fin n) :
    cost (hingeBlock tr s i b l j) ≤ 255 := by
  have := setting_cost s i b j
  simp only [cost,hingeBlock,cayleyBlock,equal,scale,wedge,inner,plus,minus,pin,unitForm,
    factor,normal,localPt,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,nodes]
  omega

theorem cost_links (tr : Tree n) (s : Pose n) (i : Fin n) :
    cost (links tr s i) ≤ 1020*n := by
  have h (b l : Bool) := cost_all _ _ (cost_hinge tr s i b l)
  simp only [links,both,cost_cat]
  have h₀ := h false false
  have h₁ := h false true
  have h₂ := h true false
  have h₃ := h true true
  omega

theorem cost_material (m : Mode) (l : Bool) (f : Face n) :
    cost (material m l f) ≤ 30+(n+1)*21 := by
  rw [material,cost_cat]
  exact Nat.add_le_add (Nat.le_refl _) (cost_all _ _ (fun _ => Nat.le_refl _))

theorem cost_separate (m : Mode) (f g : Face n) : cost (separate m f g) ≤ 25 := by
  cases m
  · exact Nat.le_refl _
  · rw [separate]
    split <;> change 3 ≤ 25 <;> decide

theorem branch_cost (tr : Tree n) (m : Mode) (s : Pose n) (i : Fin n) (f g : Face n) :
    cost (branch tr m s i f g) ≤ 1090*n+170 := by
  have q : cost (interval n) = 6 := rfl
  have u : cost (every (normalize (n := n))) ≤ (n+1)*28 :=
    cost_all _ _ (fun _ => Nat.le_refl _)
  have e : cost (equal (localPt true false (0 : Face n)) (localPt true true 0)) = 9 := rfl
  have h := cost_links tr s i
  have a := cost_material m false f
  have b := cost_material m true g
  have d := cost_separate m f g
  simp only [branch,reading,cost_cat]
  omega

theorem pair_count (tr : Tree n) (m : Mode) (s : Pose n) (i : Fin n) :
    (query tr m s i).length = (n+1)*(n+1) := by
  have h (xs : List (Face n)) :
      (xs.flatMap fun f => (List.finRange (n+1)).map (branch tr m s i f)).length =
        xs.length*(n+1) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_finRange,
        ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  simpa only [query,List.length_finRange] using h (List.finRange (n+1))

theorem symbol_bound (qs : List (Block n)) (k : Nat) (h : ∀ b ∈ qs, cost b ≤ k) :
    symbols qs ≤ qs.length * (k+1) := by
  induction qs with
  | nil => simp [symbols]
  | cons b bs ih =>
    have a := h b List.mem_cons_self
    have d := ih (fun c e => h c (List.mem_cons_of_mem _ e))
    rw [List.length_cons,Nat.succ_mul]
    change 1+cost b + symbols bs ≤ _
    omega

theorem query_cost (tr : Tree n) (m : Mode) (s : Pose n) (i : Fin n) :
    symbols (query tr m s i) ≤ (n+1)*(n+1)*(1090*n+171) := by
  rw [← pair_count tr m s i]
  apply symbol_bound _ (1090*n+170)
  intro b hb
  obtain ⟨f,g,rfl⟩ := (query_mem ..).mp hb
  exact branch_cost _ _ _ _ _ _

end Bloom.Search
