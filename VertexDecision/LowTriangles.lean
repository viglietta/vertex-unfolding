import VertexDecision.SmallRadii
import VertexDecision.Hubs

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Plane Cell Filter _root_.Topology
open Plates Compass

variable {U K R : Type} (A : Pins U K R)

def StrictBlocks (Y : Belt R → V2) := ∀ z w : Token R, A.plates.loc z = A.plates.loc w →
  w ≠ z → w ≠ A.plates.proceed z →
  0 < Cell.turn (Y (A.plates.low z)) (Y (A.plates.low (A.plates.proceed z))) (Y (A.plates.low w))

variable {A} {X : A.Bottom → V2} (G : A.Drawing X)

namespace Drawing
include G

theorem weak {x y : R} (h : A.owner x = A.owner y) :
    0 ≤ Cell.turn (A.site X x) (A.site X (A.along x)) (A.site X y) := by
  by_cases e : y = x
  · subst y
    simp [Cell.turn,det]
  by_cases g : y = A.along x
  · subst y
    simp [Cell.turn,det,mul_comm]
  exact (G.side x y h e g).le

theorem span {x y : R} (h : A.owner x = A.owner y) (ne : y ≠ x) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < Cell.turn (A.lowAt X t (x,0)) (A.lowAt X t (x,1)) (A.lowAt X t (y,0)) ∧
      0 < Cell.turn (A.lowAt X t (x,0)) (A.lowAt X t (x,1)) (A.lowAt X t (y,1)) := by
  have other := h.trans (A.stays y).symm
  have one : 0 < Cell.turn (A.site X x) (A.site X (A.along x)) (A.site X y) ∨
      0 < Cell.turn (A.site X x) (A.site X (A.along x)) (A.site X (A.along y)) := by
    by_cases e : y = A.along x
    · subst y
      exact .inr (G.side _ _ other (A.long _) (A.plates.next_ne _))
    · exact .inl (G.side x y h ne e)
  filter_upwards [move_both (A.site X x) (A.site X (A.along x)),approach (G.apart y),
    approach (G.apart y).symm] with t k p q
  rw [A.low_zero,A.low_one,A.low_zero,A.low_one]
  exact ⟨k _ (side_interpolate p (G.weak h) (G.weak other) one),
    k _ (side_interpolate q.reverse (G.weak h) (G.weak other) one)⟩

theorem truncation {x y : R} (h : A.owner x = A.owner y) (ne : y ≠ A.along x)
    (v : V2) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < Cell.turn (A.lowAt X t (x,1)) (A.lowAt X t (A.along x,0))
        (A.site X y + t • v) := by
  have other := (A.stays x).trans h
  have one : 0 < Cell.turn (A.site X x) (A.site X (A.along x)) (A.site X y) ∨
      0 < Cell.turn (A.site X (A.along x)) (A.site X (A.along (A.along x))) (A.site X y) := by
    by_cases e : y = x
    · subst y
      exact .inr (G.side _ _ other ne (A.long x).symm)
    · exact .inl (G.side _ _ h e ne)
  have pos := chop_limit (G.apart x).symm (G.apart (A.along x)) (G.weak h) (G.weak other) one
  filter_upwards [chop _ _ _ _ v pos] with t k
  rw [A.low_one,A.low_zero]
  exact k

theorem plate_support {z w : Token R} {u : U}
    (a : A.plates.loc z = .inl u) (b : A.plates.loc w = .inl u) (n : w ≠ z)
    (m : w ≠ A.plates.proceed z) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < Cell.turn (A.lowAt X t (A.plates.low z))
      (A.lowAt X t (A.plates.low (A.plates.proceed z))) (A.lowAt X t (A.plates.low w)) := by
  obtain ⟨x,rfl,rfl|rfl⟩ := A.low_start z u a
  · obtain ⟨y,h,rfl|rfl⟩ := A.low_start w _ b
    · have neq : y ≠ x := fun e => n (Prod.ext e rfl)
      exact (G.span h.symm neq).mono (fun _ k => k.1)
    · have neq : y ≠ x := fun e => m (Prod.ext e rfl)
      exact (G.span h.symm neq).mono (fun _ k => k.2)
  · obtain ⟨y,h,rfl|rfl⟩ := A.low_start w _ b
    · have neq : y ≠ A.along x := fun e => m (Prod.ext e rfl)
      exact G.truncation h.symm neq (A.ray X (y,0))
    · have neq : A.along y ≠ A.along x := fun e => n (Prod.ext (A.along.injective e) rfl)
      exact G.truncation ((A.stays y).trans h).symm neq (A.ray X (y,1))

theorem corner_support {z w : Token R} {b : A.Bottom}
    (a : A.plates.loc z = .inr b) (d : A.plates.loc w = .inr b)
    (n : w ≠ z) (m : w ≠ A.plates.proceed z) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < Cell.turn (A.lowAt X t (A.plates.low z))
      (A.lowAt X t (A.plates.low (A.plates.proceed z))) (A.lowAt X t (A.plates.low w)) := by
  have a' := (A.plates.loc_same z).trans a
  filter_upwards [self_mem_nhdsWithin] with t ht
  unfold lowAt
  rw [A.low_center _ b a,A.low_center _ b a',A.low_center _ b d,turn_shift]
  exact mul_pos (sq_pos_of_pos ht) (G.ring_support _ _ _ a d n m)

theorem strict [Fintype R] : ∀ᶠ t : ℝ in 𝓝[>] 0, A.StrictBlocks (A.lowAt X t) := by
  unfold StrictBlocks
  refine eventually_all.mpr fun z => eventually_all.mpr fun w => ?_
  by_cases a : A.plates.loc z = A.plates.loc w
  · by_cases n : w = z
    · exact Eventually.of_forall fun _ _ h => (h n).elim
    by_cases m : w = A.plates.proceed z
    · exact Eventually.of_forall fun _ _ _ h => (h m).elim
    cases b : A.plates.loc w with
    | inl _ => exact (G.plate_support (a.trans b) b n m).mono (fun _ h _ _ _ => h)
    | inr _ => exact (G.corner_support (a.trans b) b n m).mono (fun _ h _ _ _ => h)
  · exact Eventually.of_forall fun _ h => (a h).elim

end Drawing

variable {Y : Belt R → V2}

theorem StrictBlocks.oriented [Fintype R] (h : A.StrictBlocks Y) :
    A.plan.Oriented Y := by
  let D := A.plates.subdivision A.visible
  have good (c : A.Tile) :
      0 < Cell.turn (Y (D.start c.val)) (Y (D.start (D.next c.val))) (Y (D.start (D.hub c.val))) :=
    h c.val (D.hub c.val) (D.hub_block _).symm c.property.1.symm c.property.2.symm
  rintro ⟨k,c⟩
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) k with rfl|rfl|rfl
  · exact good c
  · rw [← Cell.rotate]
    exact good c
  · rw [Cell.rotate]
    exact good c

end VertexDecision.Cap.Pins
