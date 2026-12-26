import Bloom.DigitsWitness

namespace Bloom.Digits
open Logic (Word)
variable {m g : Nat}
abbrev Op := Bool → Bool → Bool
def gate (op : Op) (u v w : Var m g) : CNF m g :=
  [(false,false),(false,true),(true,false),(true,true)].map fun b =>
    [(u,!b.1),(v,!b.2),(w,op b.1 b.2)]

def unit (w : Var m g) (b : Bool) : CNF m g := [[(w,b)]]

theorem models_append (F G : CNF m g) (σ : Var m g → Bool) :
    Models (F ++ G) σ ↔ Models F σ ∧ Models G σ :=
  List.forall_mem_append

theorem models_unit (w : Var m g) (b : Bool) (σ : Var m g → Bool) :
    Models (unit w b) σ ↔ σ w = b := by
  simp [Models,unit]

theorem models_gate (op : Op) (u v w : Var m g) (σ : Var m g → Bool) :
    Models (gate op u v w) σ ↔ σ w = op (σ u) (σ v) := by
  constructor
  · intro h
    have e : [(u,!(σ u)),(v,!(σ v)),(w,op (σ u) (σ v))] ∈ gate op u v w := by
      apply List.mem_map.mpr
      refine ⟨(σ u,σ v),?_,rfl⟩
      cases σ u <;> cases σ v <;> simp
    obtain ⟨l,mem,eq⟩ := h _ e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · simp at eq
    · simp at eq
    · exact eq
  · intro e C mem
    obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp mem
    by_cases hu : σ u = a
    · by_cases hv : σ v = b
      · exact ⟨(w,op a b), by simp,by rw [hu,hv] at e; exact e⟩
      · refine ⟨(v,!b),by simp,?_⟩
        change σ v = !b
        cases h : σ v <;> cases b <;> simp_all
    · refine ⟨(u,!a),by simp,?_⟩
      change σ u = !a
      cases h : σ u <;> cases a <;> simp_all

theorem short_append {F G : CNF m g} (s : Short F) (t : Short G) : Short (F ++ G) :=
  List.forall_mem_append.mpr ⟨s,t⟩

theorem short_gate (op : Op) (u v w : Var m g) : Short (gate op u v w) := by
  intro C h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  simp

theorem short_unit (w : Var m g) (b : Bool) : Short (unit w b) := by simp [Short,unit]

theorem gate_length (op : Op) (u v w : Var m g) : (gate op u v w).length = 4 := rfl

end Bloom.Digits
