import VertexDecision.FullRoof
import VertexDecision.UpperShared

noncomputable section
namespace VertexDecision.Walls
open Flare Cap Relation

variable {W V B F U : Type} {σ : W ≃ W} (A : Deck σ V F) (C : Base σ B U)

def rule (f g : Face F U W) :=
  ∀ x y, x ≠ y → uses A C f x → uses A C f y → uses A C g x → uses A C g y →
    edge A C x y ∧ ∀ z, uses A C f z → uses A C g z → z = x ∨ z = y

def traceable (A : Deck σ V F) :=
  ∀ f w x y z, x ≠ y → A.inc f x → A.inc f y → A.inc f z →
    A.top w x → A.top w y → A.top w z → z = x ∨ z = y

theorem invert {f g : Face F U W} (h : rule A C f g) : rule A C g f := by
  intro x y ne a b p q
  obtain ⟨e,k⟩ := h x y ne p q a b
  exact ⟨e,fun z l r => k z r l⟩

theorem roof_wall (h : traceable A) (f : F) (w : W) : rule A C (.inl f) (wall w) := by
  rintro (x|x) (y|y) ne a b p q
  · have xy := fun e => ne (congrArg Sum.inl e)
    refine ⟨(A.seam x y w xy p q ⟨f,a,b⟩).1,?_⟩
    rintro (z|z) u v
    · exact (h f w x y z xy a b u p q v).imp (congrArg Sum.inl) (congrArg Sum.inl)
    · exact False.elim u
  · exact False.elim b
  · exact False.elim a
  · exact False.elim a

theorem roof_plate (f : F) (u : U) : rule A C (.inl f) (plate u) := by
  rintro (x|x) y _ a _ p _
  · exact False.elim p
  · exact False.elim a

theorem plate_wall (i : U) (w : W) : rule A C (plate i) (wall w) := by
  rintro (x|x) (y|y) ne a b p q
  · exact False.elim a
  · exact False.elim a
  · exact False.elim b
  · have xy : x ≠ y := fun e => ne (congrArg Sum.inr e)
    refine ⟨⟨xy,w,p,q⟩,?_⟩
    rintro (z|z) u v
    · exact False.elim u
    · change feet σ C.floor w z at v
      rcases feet_pair C xy p q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact v.imp (congrArg Sum.inr) (congrArg Sum.inr)
      · exact v.symm.imp (congrArg Sum.inr) (congrArg Sum.inr)

theorem mixed_walls {w v : W} (ne : w ≠ v) {x : V} {b : B}
    (a : A.top w x) (p : A.top v x) (m : feet σ C.floor w b) (n : feet σ C.floor v b) :
    riser A C x b := by
  obtain ⟨u,rfl⟩ := A.same w v x ne a p
  have i : feet σ C.floor w (C.floor u) :=
    ((A.support w u).mp a).imp (congrArg C.floor) (congrArg C.floor)
  have j : feet σ C.floor v (C.floor u) :=
    ((A.support v u).mp p).imp (congrArg C.floor) (congrArg C.floor)
  exact ⟨u,rfl,Classical.byContradiction fun h => ne (C.distinct w v b _ h m i n j)⟩

theorem two_walls {w v : W} (diff : w ≠ v) : rule A C (wall w) (wall v) := by
  have up {x y : V} (a : A.top w x) (b : A.top w y) (p : A.top v x) (q : A.top v y) : x = y :=
    Classical.byContradiction fun h => diff (A.pairUnique w v x y h a b p q)
  have low {x y : B} (a : feet σ C.floor w x) (b : feet σ C.floor w y)
      (p : feet σ C.floor v x) (q : feet σ C.floor v y) : x = y :=
    Classical.byContradiction fun h => diff (C.distinct w v x y h a b p q)
  rintro (x|x) (y|y) ne a b p q
  · exact (ne (congrArg Sum.inl (up a b p q))).elim
  · refine ⟨mixed_walls A C diff a p b q,?_⟩
    rintro (z|z) f g
    · exact .inl (congrArg Sum.inl (up f a g p))
    · exact .inr (congrArg Sum.inr (low f b g q))
  · refine ⟨mixed_walls A C diff b q a p,?_⟩
    rintro (z|z) f g
    · exact .inr (congrArg Sum.inl (up f b g q))
    · exact .inl (congrArg Sum.inr (low f a g p))
  · exact (ne (congrArg Sum.inr (low a b p q))).elim

theorem shared (upper : Clean A.inc A.adj) (limit : traceable A) :
    Clean (uses A C) (edge A C) := by
  rintro (f|i|w) (g|j|v) x y ne
  · cases x with
    | inr _ => exact fun _ p => False.elim p
    | inl x =>
      cases y with
      | inr _ => exact fun _ _ p => False.elim p
      | inl y =>
        intro xy a b c d
        obtain ⟨e,k⟩ := upper f g x y (fun h => ne (congrArg Sum.inl h))
          (fun h => xy (congrArg Sum.inl h)) a b c d
        refine ⟨e,?_⟩
        rintro (z|z) p q
        · exact (k z p q).imp (congrArg Sum.inl) (congrArg Sum.inl)
        · exact False.elim p
  · exact roof_plate A C f j x y
  · exact roof_wall A C limit f v x y
  · exact invert A C (roof_plate A C g i) x y
  · cases x with
    | inl _ => exact fun _ p => False.elim p
    | inr x =>
      cases y with
      | inl _ => exact fun _ _ p => False.elim p
      | inr y =>
        intro xy a b c d
        exact (xy (congrArg Sum.inr (C.proper i j x y
          (fun e => ne (by rw [e])) a c b d))).elim
  · exact plate_wall A C i v x y
  · exact invert A C (roof_wall A C limit g w) x y
  · exact invert A C (plate_wall A C j w) x y
  · exact two_walls A C (fun h => ne (by rw [h])) x y

end VertexDecision.Walls

namespace VertexDecision.Cap.Outline

variable {V T P B U : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool) (chart : Chart P sel)
variable [Fintype P] [Fintype T]
variable (C : Walls.Base L.perm B U)
variable (count : Fintype.card T + 2 = Fintype.card (Option P))

theorem full_shared :
    let A := L.deck special sel order chart count C
    Clean (Walls.uses A C) (Walls.edge A C) :=
  Walls.shared _ _ (L.upper_clean special sel order chart)
    (fun _ _ _ _ _ ne => L.upper_two special sel order chart ne)

end VertexDecision.Cap.Outline
