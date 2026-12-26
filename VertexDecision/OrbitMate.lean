import VertexDecision.OrbitSides

namespace VertexDecision.Scan
open Cap Cap.Pins Cap.Plates

variable {U K R : Type} [DecidableEq U] [DecidableEq R] [Fintype R]
  (A : Pins U K R) (es : List K) (all : ∀ i, i ∈ es)

local notation "B" => A.plates.subdivision A.visible
include all

theorem opposite_eq (s : Side A.Tile) : opposite A es s = forget A (A.plan.mate s) := by
  simp only [opposite,raw_eq A es all,lift_eq A es all]
  change (if forget A ((B).lift ((B).raw s)) = forget A s then
    forget A ((B).lift ((B).seam ((B).raw s))) else _) = forget A ((B).mate s)
  rcases (B).classify s with ⟨z,rfl⟩|⟨x,y,u,rfl|rfl⟩
  · rw [(B).drop_lift,ite_eq_left rfl]
    exact congrArg _ ((B).single (.inl ⟨z,rfl,rfl⟩) ((B).valid _))
  · rw [ite_eq_right (fun e => ((B).fresh u _).1 (forget_inj A e))]
    have t := (B).single (.inr ⟨x,y,u,.inl ⟨rfl,rfl⟩⟩) ((B).valid _)
    rw [← t]
    exact Prod.ext rfl u
  rw [ite_eq_right (fun e => ((B).fresh u _).2 (forget_inj A e))]
  have t := (B).single (.inr ⟨x,y,u,.inr ⟨rfl,rfl⟩⟩) ((B).valid _)
  rw [← t]
  exact Prod.ext rfl ((B).next.symm_apply_eq.mpr u.symm)

def label (w : Option A.WallIndex) : Belt R :=
  w.elim (A.along.symm A.root,2) Subtype.val

def wallKey (w : Option A.WallIndex) := lift A es (Plates.onBelt (label A w))

theorem wallKey_eq (w : Option A.WallIndex) : wallKey A es w = forget A (A.plan.wall w) :=
  lift_eq A es all _

def wall (w : Option A.WallIndex) : Side A.Tile :=
  let s := wallKey A es w
  (s.1,⟨s.2,by
    change (B).Live (wallKey A es w).2
    rw [wallKey_eq A es all]
    exact (A.plan.wall w).2.property⟩)

def mate (s : Side A.Tile) : Side A.Tile :=
  let t := opposite A es s
  (t.1,⟨t.2,by
    change (B).Live (opposite A es s).2
    rw [opposite_eq A es all]
    exact (A.plan.mate s).2.property⟩)

theorem wall_eq (w : Option A.WallIndex) : wall A es all w = A.plan.wall w :=
  forget_inj A (wallKey_eq A es all w)

theorem mate_eq (s : Side A.Tile) : mate A es all s = A.plan.mate s :=
  forget_inj A (opposite_eq A es all s)

def special : A.WallIndex :=
  ⟨(A.along.symm A.root,1),fun h => (by decide : (1:Fin 4) ≠ 2) (congrArg Prod.snd h)⟩

end VertexDecision.Scan
