import VertexDecision.DiskCycles
import VertexDecision.PatchIncidence

namespace VertexDecision.Circuit
open Relation

variable {A : Type} {n : ℕ}

def neighbor (i j : Fin n) :=
  i.val+1 = j.val ∨ j.val+1 = i.val ∨
    (i.val = 0 ∧ j.val+1 = n) ∨ (j.val = 0 ∧ i.val+1 = n)

instance (i j : Fin n) : Decidable (neighbor i j) := by unfold neighbor; infer_instance

theorem standard (h : 3 ≤ n) : Circuit (fun _ : Fin n => True) neighbor := by
  let o : Fin n := ⟨0,by omega⟩
  have visit (i : Fin n) : ReflTransGen neighbor o i := by
    rcases i with ⟨i,p⟩
    induction i with
    | zero => exact .refl
    | succ i ih => exact (ih (by omega)).tail (.inl rfl)
  refine ⟨⟨o,trivial⟩,?_,?_⟩
  · intro i _
    let left : Fin n := ⟨if i.val = 0 then n-1 else i.val-1,by split <;> omega⟩
    let right : Fin n := ⟨if i.val+1 = n then 0 else i.val+1,by split <;> omega⟩
    refine ⟨left,right,?_,?_⟩
    · simp only [left,right,ne_eq,Fin.ext_iff]
      split_ifs <;> omega
    · intro j
      simp only [left,right,neighbor,Fin.ext_iff,and_true]
      split_ifs <;> omega
  · intro i j _ _
    have reverse (k : Fin n) (w : ReflTransGen neighbor o k) : ReflTransGen neighbor k o := by
      induction w with
      | refl => exact .refl
      | tail _ e ih =>
        exact .head (by unfold neighbor at *; omega) ih
    exact (reverse i (visit i) |>.trans (visit j)).mono (fun _ _ e => ⟨e,trivial,trivial⟩) _ _

theorem enumerate {q : A → Prop} {S : A → A → Prop}
    (h : 3 ≤ n) (f : Fin n → A) (inj : Function.Injective f)
    (all : ∀ x, q x ↔ ∃ i, f i = x)
    (rule : ∀ i j, S (f i) (f j) ↔ neighbor i j) : Circuit q S := by
  apply (standard h).map f inj _ rule
  simpa using all

theorem fromCycle {q : A → Prop} {S : A → A → Prop} (v : List A)
    (simplicity : v.Nodup) (h : 3 ≤ v.length)
    (all : ∀ x, q x ↔ x ∈ v)
    (rule : ∀ i j, S (v.get i) (v.get j) ↔ neighbor i j) : Circuit q S :=
  enumerate h v.get (List.nodup_iff_injective_get.mp simplicity)
    (fun x => (all x).trans List.mem_iff_get) rule

end VertexDecision.Circuit
