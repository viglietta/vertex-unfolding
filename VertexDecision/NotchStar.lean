import VertexDecision.UpperCourt

noncomputable section
namespace VertexDecision.Slice
open Flare Cell
open scoped Classical

variable {I : Type} {Y : I → V2} {a b c z : I} {S R : Set I}

def Star (a b c z : I) (S : Set I) : Prop :=
  S = {a,b,z} ∨ S = {b,c,z} ∨ S = {c,a,z}

theorem Star.switch (p : Star a b c z S) : Star b c a z S :=
  p.elim (fun e => .inr (.inr e)) (fun e => e.imp id Or.inl)

theorem Star.meet (h : Fan (Y z) (Y a) (Y b) (Y c))
    (p : Star a b c z S) (q : Star a b c z R) : Meet Y S R := by
  have step {a b c : I} (k : Fan (Y z) (Y a) (Y b) (Y c)) :
      Meet Y {a,b,z} {b,c,z} := by
    refine across (a := z) (b := b) ?_ (finish _ _).le (start _ _).le
      (.inr ⟨finish _ _,by simp⟩) (.inl k.2.1) (.inr ⟨start _ _,by simp⟩)
    rw [reverse]
    exact neg_nonpos.mpr k.1.le
  rcases p with rfl|rfl|rfl <;> rcases q with rfl|rfl|rfl
  · exact Meet.refl _ _
  · exact step h
  · exact (step h.rotate.rotate).symm
  · exact (step h).symm
  · exact Meet.refl _ _
  · exact step h.rotate
  · exact step h.rotate.rotate
  · exact (step h.rotate).symm
  · exact Meet.refl _ _

def Subdivide (Y : I → V2) (P S : Set I) : Prop :=
  ∀ i ∈ S, i ∈ P ∨ ∃ a b c, P = {a,b,c} ∧ Fan (Y i) (Y a) (Y b) (Y c)

theorem Star.refines (h : Fan (Y z) (Y a) (Y b) (Y c))
    (p : Star a b c z S) : Subdivide Y {a,b,c} S := by
  intro i e
  by_cases same : i = z
  · subst i
    exact .inr ⟨_,_,_,rfl,h⟩
  left
  rcases p with rfl|rfl|rfl <;> simp at e ⊢ <;> tauto

theorem Subdivide.span {P Q : Set I} (p : Subdivide Y P S)
    (t : Proper Y P) (ne : ¬P ⊆ Q) : Span Y P Q id Y S := by
  refine ⟨rfl,t,?_,?_⟩
  · intro i e
    rcases p i e with g | ⟨a,b,c,rfl,k⟩
    · exact subset_convexHull _ _ ⟨i,g,rfl⟩
    simp only [Set.image_insert_eq,Set.image_singleton]
    exact interior_subset k.interior
  · intro f flat eq i e
    rcases p i e with g | ⟨a,b,c,rfl,k⟩
    · exact original rfl g eq
    have hp := center_positive k ne flat eq
    exact ⟨hp.le,fun k => (hp.ne' k).elim⟩

theorem proper_missing {P Q : Set I} (p : Proper Y P) (q : Proper Y Q)
    (ne : P ≠ Q) : ¬P ⊆ Q := by
  intro h
  have g : ¬Q ⊆ P := fun k => ne (Set.Subset.antisymm h k)
  have few := q.few g
  rw [Set.inter_eq_self_of_subset_right h] at few
  obtain ⟨a,b,c,rfl,k⟩ := p
  rcases few a (by simp) b (by simp) c (by simp) with e|e|e
  · subst b; exact k (by simp [turn,Plane.det])
  · subst c; exact k (by simp [turn,Plane.det])
  · subst c; exact k (by simp [turn,Plane.det,mul_comm])

theorem Subdivide.meet {P Q : Set I} (p : Subdivide Y P S) (q : Subdivide Y Q R)
    (t : Proper Y P) (u : Proper Y Q) (ne : P ≠ Q) (h : Meet Y P Q) : Meet Y S R := by
  have a := proper_missing t u ne
  have b := proper_missing u t ne.symm
  exact (p.span t a).meet (q.span u b) h (t.few a)

theorem ordered_fan {d e : I}
    (ab : 0 < turn (Y c) (Y a) (Y b)) (_cd : 0 < turn (Y c) (Y d) (Y e))
    (bd : b = d ∨ 0 < turn (Y c) (Y b) (Y d))
    (be : 0 < turn (Y c) (Y b) (Y e)) :
    Meet Y {a,b,c} {d,e,c} ∧ ({a,b,c} : Set I) ≠ {d,e,c} := by
  have weak : turn (Y c) (Y b) (Y a) ≤ 0 := by rw [reverse]; exact neg_nonpos.mpr ab.le
  refine ⟨across (a := c) (b := b) weak (finish _ _).le (start _ _).le ?_
    (.inl be) (.inr ⟨start _ _,by simp⟩),?_⟩
  · rcases bd with rfl|p
    · exact .inr ⟨finish _ _,by simp⟩
    · exact .inl p
  intro k
  have t : e ∈ ({a,b,c} : Set I) := by rw [k];simp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at t
  rcases t with rfl|rfl|rfl
  · exact be.not_ge weak
  · exact be.ne' (finish _ _)
  · exact be.ne' (start _ _)

end VertexDecision.Slice
