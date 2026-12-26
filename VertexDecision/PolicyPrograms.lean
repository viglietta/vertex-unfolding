import VertexDecision.PolicyInput

namespace VertexDecision.PolicyPrint
open Flare Variants ETR

theorem shared_formula {F V : Type} [DecidableEq F] [DecidableEq V]
    (fs : List F) (vs : F → List V) (d : Frame F V) (pos : V → Point) (root : F) (p : Policy) :
    build fs vs d pos root (expand (compress p)) = build fs vs d pos root p := by
  rw [round_trip_policy]
  rcases p with ⟨a,b,c,e,u,_|_⟩ <;> rfl

theorem shared_word (x : Binary.Word) (d : InputFrame (Binary.surface x)) (p : Policy) :
    translate x d (expand (compress p)) = translate x d p := by
  unfold translate emit
  split
  · rw [print,print,shared_formula]
  rfl

theorem same_program (x : Binary.Word) (d : InputFrame (Binary.surface x)) (p q : Policy)
    (eq : compress p = compress q) : translate x d p = translate x d q := by
  rw [← shared_word x d p,eq,shared_word]

def menu (x : Binary.Word) (d : InputFrame (Binary.surface x)) : Finset Binary.Word :=
  (Finset.univ : Finset Index).image (fun i => translate x d (expand i))

theorem menu_size (x : Binary.Word) (d : InputFrame (Binary.surface x)) :
    (menu x d).card ≤ 40 :=
  Finset.card_image_le.trans_eq (Finset.card_univ.trans index_count)

theorem all_policies {x : Binary.Word} (valid : Binary.valid x)
    (d : InputFrame (Binary.surface x)) :
    (menu x d).card ≤ 40 ∧
    (∀ y ∈ menu x d, y.length ≤ outputBound x.length) ∧
    (∀ p : Policy, translate x d p ∈ menu x d ∧
      (Binary.sat (translate x d p) ↔ answer (Binary.surface x) d p)) := by
  refine ⟨menu_size x d,?_,?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact (binary_membership valid d (expand i)).1
  intro p
  exact ⟨Finset.mem_image.mpr ⟨compress p,Finset.mem_univ _,shared_word x d p⟩,
    (binary_membership valid d p).2⟩

end VertexDecision.PolicyPrint
