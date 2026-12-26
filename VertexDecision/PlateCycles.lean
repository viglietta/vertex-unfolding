import VertexDecision.LabelWalls
import VertexDecision.DiskCycles

noncomputable section
namespace VertexDecision.Cap.Plates
open Walls Relation
open scoped Classical
variable {U K B R : Type} (A : Plates U K B R)

theorem occupied (u : U) : ∃ x, A.owner x = u := by
  cases A.tree.1 (A.owner A.root) u with
  | refl => exact ⟨_,rfl⟩
  | tail _ p =>
    obtain ⟨k,⟨_,e⟩|⟨e,_⟩⟩ := p
    · exact ⟨_,(A.second k).trans e⟩
    · exact ⟨_,(A.first k).trans e⟩

theorem previous (x : R) : A.owner (A.along.symm x) = A.owner x :=
  (A.stays _).symm.trans (congrArg _ (A.along.apply_symm_apply x))

theorem side_pair (u : U) {a b : B} (pa : A.uses u a) (pb : A.uses u b)
    (h : sole A.base a b) : ∃ x, A.owner x = u ∧
    ((A.point x = a ∧ A.point (A.along x) = b) ∨
     (A.point x = b ∧ A.point (A.along x) = a)) := by
  obtain ⟨ne,w,p,q⟩ := h
  obtain ⟨_,f⟩ := A.two ne p q
  refine ⟨w.1,?_,by grind⟩
  apply (A.support_side _).unique ⟨A.seen _,A.next_use _⟩
  rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨pa,pb⟩
  · exact ⟨pb,pa⟩

theorem true_side (x : R) : sole A.base (A.point x) (A.point (A.along x)) :=
  ⟨(A.side_ne _).symm,(x,0),.inl rfl,.inr rfl⟩

theorem plate_circuit (u : U) : Circuit (A.uses u) (sole A.base) := by
  constructor
  · obtain ⟨x,rfl⟩ := A.occupied u
    exact ⟨_,A.seen x⟩
  · rintro a ⟨x,rfl,rfl⟩
    refine ⟨A.point (A.along x),A.point (A.along.symm x),?_,?_⟩
    · intro h
      have e := A.unique _ _ ((A.stays x).trans (A.previous x).symm) h
      exact A.long x ((congrArg _ e).trans (A.along.apply_symm_apply x))
    · intro b
      constructor
      · rintro ⟨e,h⟩
        obtain ⟨y,g,⟨a,b⟩|⟨b,a⟩⟩ := A.side_pair _ (A.seen x) h e
        · obtain rfl := A.unique _ _ g a
          exact .inl b.symm
        · have h' := A.unique _ _ ((A.stays y).trans g) a
          exact .inr (b.symm.trans (congrArg A.point (A.along.eq_symm_apply.mpr h')))
      · rintro (rfl|rfl)
        · exact ⟨A.true_side x,A.next_use x⟩
        · have h := A.true_side (A.along.symm x)
          rw [Equiv.apply_symm_apply] at h
          obtain ⟨ne,w,a,b⟩ := h
          exact ⟨⟨ne.symm,w,b,a⟩,_,A.previous x,rfl⟩
  · rintro a b ⟨x,rfl,rfl⟩ ⟨y,h,rfl⟩
    have walk := A.cycle x y h.symm
    clear h
    have seq (z : R) (path : Cyclic A.along x z) : A.owner z = A.owner x ∧
        ReflTransGen (fun a b => sole A.base a b ∧ A.uses (A.owner x) a ∧ A.uses (A.owner x) b)
          (A.point x) (A.point z) := by
      induction path with
      | refl => exact ⟨rfl,.refl⟩
      | @tail u v _ e ih =>
        subst v
        exact ⟨(A.stays u).trans ih.1,ih.2.tail ⟨A.true_side _,⟨_,ih.1,rfl⟩,
          ⟨_,(A.stays u).trans ih.1,rfl⟩⟩⟩
    exact (seq y walk).2

variable [Fintype R]
variable {V T : Type} (L : Outline V T A.Label) (agree : ∀ w, L.succ w = A.walk w)

theorem base_circuit (u : U) :
    Circuit ((A.bands L agree).plate u) (sole (A.bands L agree)) := by
  have eq : sole (A.bands L agree) = sole A.base := by
    have feet_mark (w : Option A.Label) (b : B) :
        feet L.perm (A.bands L agree).floor w b ↔ feet A.march A.ground (A.mark w) b := by
      change (b = A.ground (A.mark w) ∨ b = A.ground (A.mark (L.succ w))) ↔ _
      rw [agree,A.marked]
      rfl
    funext a b
    apply propext
    simp only [sole,feet_mark]
    refine and_congr_right (fun _ => ?_)
    constructor
    · exact fun ⟨w,h⟩ => ⟨_,h⟩
    · rintro ⟨w,h⟩
      exact ⟨A.mark.symm w,by rw [Equiv.apply_symm_apply]; exact h⟩
  rw [eq]
  exact A.plate_circuit u

end VertexDecision.Cap.Plates
