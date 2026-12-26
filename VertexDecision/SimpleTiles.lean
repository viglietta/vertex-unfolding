import VertexDecision.OutlineSimple

noncomputable section
namespace VertexDecision.Cap
open Flare Plane Cell

namespace Blocks
variable {Z F V W : Type} (A : Blocks Z F V W)

def stamp : Side A.Chip → Z
  | (0,c) => c.val
  | (1,c) => A.next c.val
  | (2,c) => A.hub c.val

theorem stamp_block (s : Side A.Chip) : A.block (A.stamp s) = A.block s.2.val := by
  rcases s with ⟨i,c⟩
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · rfl
  · exact A.same _
  · exact A.hub_block _

theorem stamp_point (s : Side A.Chip) : A.point s = A.start (A.stamp s) := by
  rcases s with ⟨i,c⟩
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl

theorem stamp_distinct (s j : Side A.Chip)
    (eq : A.block s.2.val = A.block j.2.val)
    (a : A.point s = A.point j) (b : A.point (turn s) = A.point (turn j)) : s = j := by
  rw [A.stamp_point,A.stamp_point] at a b
  have start := A.distinct _ _ ((A.stamp_block s).trans (eq.trans (A.stamp_block j).symm)) a
  have finish := A.distinct _ _ ((A.stamp_block (turn s)).trans
    (eq.trans (A.stamp_block (turn j)).symm)) b
  have k := congrArg A.seed eq
  rcases s with ⟨i,x⟩
  rcases j with ⟨m,y⟩
  change A.hub x.val = A.hub y.val at k
  have three := (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2)
  rcases three i with rfl|rfl|rfl <;> rcases three m with rfl|rfl|rfl
  · exact Prod.ext rfl (Subtype.ext start)
  · exact (x.property.2 (finish.trans k.symm)).elim
  · exact (x.property.1 (start.trans k.symm)).elim
  · exact (y.property.2 (finish.symm.trans k)).elim
  · exact Prod.ext rfl (Subtype.ext (A.next.injective start))
  · exact (x.property.2 (start.trans k.symm)).elim
  · exact (y.property.1 (start.symm.trans k)).elim
  · exact (y.property.2 (start.symm.trans k)).elim
  · exact Prod.ext rfl (Subtype.ext finish)

variable {A} {Y : V → V2}

theorem Positive.face (h : A.Positive Y) (s : Side A.Chip) :
    0 < Cell.turn (Y (A.point s)) (Y (A.point (turn s))) (Y (A.point (prev s))) := by
  rcases s with ⟨i,c⟩
  have k := h c.val (A.hub c.val) (A.hub_block _).symm c.property.1.symm c.property.2.symm
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact k
  · rw [← Cell.rotate]
    exact k
  · rw [Cell.rotate]
    exact k

theorem stamp_in (s : Side A.Chip) : A.point s ∈ A.sheet (A.block s.2.val) :=
  ⟨_,A.stamp_block _,(A.stamp_point s).symm⟩

theorem Positive.tangent (h : A.Positive Y) {s : Side A.Chip} {f : V2 → ℝ}
    (left : ∀ z, A.block z = A.block s.2.val → 0 ≤ f (Y (A.start z)))
    (a : f (Y (A.point s)) = 0) (b : f (Y (A.point (turn s))) = 0)
    {z : Z} (fdef : f = Cell.turn (Y (A.start z)) (Y (A.start (A.next z))))
    (eq : A.block z = A.block s.2.val) : A.point s = A.start z := by
  subst f
  rw [A.stamp_point] at a b ⊢
  rcases (h.weak (eq.trans (A.stamp_block s).symm)).2 a with e|e
  · rw [e]
  rcases (h.weak (eq.trans (A.stamp_block (turn s)).symm)).2 b with g|g
  · have k := h.face s
    rw [A.stamp_point,A.stamp_point (turn s),A.stamp_point (prev s),e,g] at k
    have neg (a b c : V2) : Cell.turn b a c = -Cell.turn a b c := by
      simp [Cell.turn,det]; ring
    rw [neg] at k
    exact (not_lt.mpr (left _ (A.stamp_block (prev s))) (neg_pos.mp k)).elim
  · have k := h.face s
    rw [A.stamp_point,A.stamp_point (turn s),e,g] at k
    simp [Cell.turn,det] at k

theorem Positive.seam (h : A.Positive Y) {s j : Side A.Chip}
    (a : A.point s = A.point j) (b : A.point (turn s) = A.point (turn j))
    (cut : A.Touch (A.block s.2.val) (A.block j.2.val)) : False := by
  obtain ⟨z,w,sz,jw,zw,wz⟩ := cut
  let f := Cell.turn (Y (A.start z)) (Y (A.start (A.next z)))
  let g := Cell.turn (Y (A.start w)) (Y (A.start (A.next w)))
  have l (x : Z) (e : A.block x = A.block s.2.val) : 0 ≤ f (Y (A.start x)) :=
    (h.weak (sz.trans e.symm)).1
  have r (x : Z) (e : A.block x = A.block j.2.val) : 0 ≤ g (Y (A.start x)) :=
    (h.weak (jw.trans e.symm)).1
  have zero (t u : Side A.Chip) (eq : t.2 = s.2) (eq' : u.2 = j.2)
      (p : A.point t = A.point u) : f (Y (A.point t)) = 0 ∧ g (Y (A.point u)) = 0 := by
    have lo := l _ ((A.stamp_block t).trans (congrArg (fun c : A.Chip => A.block c.val) eq))
    have hi := r _ ((A.stamp_block u).trans (congrArg (fun c : A.Chip => A.block c.val) eq'))
    rw [← A.stamp_point] at lo hi
    have neg : f (Y (A.point t)) = -g (Y (A.point u)) := by
      unfold f g
      rw [p,← zw,← wz]
      simp [Cell.turn,det]
      ring
    constructor <;> linarith
  have one := zero s j rfl rfl a
  have two := zero (turn s) (turn j) rfl rfl b
  have e := h.tangent l one.1 two.1 rfl sz
  have d := h.tangent r one.2 two.2 rfl jw
  exact A.no_loop z (A.distinct _ _ (A.same _)
    (wz.symm.trans (d.symm.trans (a.symm.trans e))))

theorem CleanPlan.direct (h : A.CleanPlan Y) (s j : Side A.Chip)
    (a : A.point s = A.point j) (b : A.point (turn s) = A.point (turn j)) : s = j := by
  apply A.stamp_distinct _ _ _ a b
  by_contra e
  rcases h.2 _ _ e with k|⟨n,c,l,r⟩
  · exact h.1.seam a b k
  have u := l _ (A.stamp_block s)
  have v := r _ (A.stamp_block j)
  unfold Located at u v
  rw [← A.stamp_point] at u v
  rw [a] at u
  exact lt_asymm u v

end Blocks

namespace Pins
variable {U K R : Type} [Fintype R] {A : Pins U K R} {Y : Plates.Belt R → V2}

theorem simple_tiles (h : A.grid.CleanPlan Y) : A.plan.Simple := by
  apply A.plan.direct_simple h.direct
  intro w e
  have m := congrArg A.plates.mark e
  rw [A.ordered,A.ordered,A.plates.marked,A.plates.marked] at m
  suffices ∀ x, A.plates.march (A.plates.march x) ≠ x from this _ m
  rintro ⟨x,i⟩
  rcases Plates.phases i with rfl|rfl|rfl|rfl <;> intro q
  · exact (by decide : (2 : Fin 4) ≠ 0) (congrArg Prod.snd q)
  · exact (by decide : (3 : Fin 4) ≠ 1) (congrArg Prod.snd q)
  · exact (by decide : (0 : Fin 4) ≠ 2) (congrArg Prod.snd q)
  · exact (by decide : (1 : Fin 4) ≠ 3) (congrArg Prod.snd q)

end Pins
end VertexDecision.Cap
