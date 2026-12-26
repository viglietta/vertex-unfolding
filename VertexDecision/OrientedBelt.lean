import VertexDecision.OrientedSphereBase
import VertexDecision.LabelWalls

noncomputable section
namespace VertexDecision.Walls
open Flare

variable {W V B F U I : Type} {σ : W ≃ W} (A : Deck σ V F) (C : Base σ B U)
    (e : Face F U W ≃ I)
    (D : Direction (fun f => uses A C (e.symm f)) (edge A C))

def rises (w : W) := D.forward (e (.inr (.inr w))) (.inr (C.floor w)) (.inl (A.ridge w))

local notation "low" => fun w => (Sum.inr (C.floor w) : Vertex V B)
local notation "high" => fun w => (Sum.inl (A.ridge w) : Vertex V B)
local notation "atWall" => fun w => e (Sum.inr (Sum.inr w))
local notation "onFace" => fun f => uses A C (e.symm f)

theorem lower_inc (w : W) :
    (onFace) ((atWall) w) ((low) w) ∧ (onFace) ((atWall) w) ((low) (σ w)) ∧
    (onFace) ((atWall) w) ((high) w) ∧ (onFace) ((atWall) w) ((high) (σ w)) := by
  simp [uses,A.support,feet]

theorem upright (w : W) : edge A C ((low) w) ((high) w) := ⟨w,rfl,rfl⟩

theorem across {w : W} (h : side σ C.floor w) : edge A C ((low) w) ((low) (σ w)) :=
  ⟨h,w,.inl rfl,.inr rfl⟩

theorem rise_step (w : W) : rises A C e D w ↔ rises A C e D (σ w) := by
  obtain ⟨a,b,c,d⟩ := lower_inc A C e w
  obtain ⟨a',_,c',_⟩ := lower_inc A C e (σ w)
  have h := D.opposite (f := (atWall) w) (g := (atWall) (σ w))
    (by intro t; exact no_loop C w (Sum.inr.inj (Sum.inr.inj (e.injective t))).symm)
    (upright A C (σ w)) b d a' c'
  by_cases t : C.floor w = C.floor (σ w)
  · have k := upright A C w
    change edge A C (.inr (C.floor w)) (.inl (A.ridge w)) at k
    rw [t] at k
    have g := D.through (Sum.inl_injective.ne (A.unique.ne (no_loop C w).symm)) k
      (upright A C (σ w)) b c d
    unfold rises
    rw [t,g,h,not_not]
  have r := across A C t
  have i := D.through (by simp) (upright A C w) r a c b
  have j := D.reverse r a b
  have k := D.through (by simp) (both A C _ _ r) (upright A C (σ w)) b a d
  unfold rises
  rw [i,j,k,h,not_not,not_not]

theorem rise_all {w v : W} (path : Cap.Cyclic σ w v) : rises A C e D w ↔ rises A C e D v := by
  induction path with
  | refl => exact Iff.rfl
  | @tail a b _ t ih =>
    subst b
    exact ih.trans (rise_step A C e D _)

theorem rise_plate {w : W} {u : U} (h : side σ C.floor w)
    (x : C.plate u (C.floor w)) (y : C.plate u (C.floor (σ w))) :
    rises A C e D w ↔ D.forward (e (.inr (.inl u))) ((low) w) ((low) (σ w)) := by
  obtain ⟨a,b,c,_⟩ := lower_inc A C e w
  have r := across A C h
  have i := D.through (by simp) (upright A C w) r a c b
  have j := D.opposite (f := (atWall) w) (g := e (.inr (.inl u))) (by simp) r a b
    (by rw [Equiv.symm_apply_apply]; exact x) (by rw [Equiv.symm_apply_apply]; exact y)
  unfold rises
  rw [i,j,not_not]

end VertexDecision.Walls
