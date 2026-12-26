import VertexDecision.FrameInvariantReverse
import VertexDecision.OrientedWallStart

namespace VertexDecision.FrameInvariant
open Flare Variants FrameRecover ContactOptions Branches SectorOrder

variable {F V : Type} {u : F → V → Prop} {z : F → V → V2} {j : V → F → F → Prop}
    {d : Frame F V} {m : V → ℕ}

def reflected (z : F → V → V2) (f : F) (v : V) := flipPoint (z f v)

theorem injective : Function.Injective flipPoint :=
  Function.LeftInverse.injective (show Function.LeftInverse flipPoint flipPoint from flip_involution)

theorem reflected_shape (i : F) : shape u (reflected z) i = flipPoint '' shape u z i := by
  have e : IsLinearMap ℝ flipPoint := by
    constructor
    · intro x y
      simp [flipPoint,add_comm]
    intro r x
    simp [flipPoint]
  unfold shape
  rw [e.image_convexHull,StrictTree.corners,StrictTree.corners,Set.image_image]
  rfl

theorem reflected_disjoint (i k : F) :
    Disjoint (shape u (reflected z) i) (shape u (reflected z) k) ↔
    Disjoint (shape u z i) (shape u z k) := by
  rw [reflected_shape,reflected_shape,Set.disjoint_iff_inter_eq_empty,
    ← Set.image_inter injective,Set.image_eq_empty,Set.disjoint_iff_inter_eq_empty]

theorem reflected_link {i k : F} {v : V} (e : StrictTree.Link u z i k v) :
    StrictTree.Link u (reflected z) i k v :=
  ⟨e.1,e.2.1,congrArg flipPoint e.2.2⟩

theorem reflected_rules {points tree : Bool} (r : Rules points tree u z) :
    Rules points tree u (reflected z) := by
  constructor
  · intro h i k ne
    rcases r.1 h i k ne with empty|⟨v,l,w⟩
    · exact .inl ((reflected_disjoint _ _).mpr empty)
    refine .inr ⟨v,reflected_link l,?_⟩
    rw [reflected_shape,reflected_shape,← Set.image_inter injective,w,Set.image_singleton]
    rfl
  intro h
  obtain ⟨T,g⟩ := r.2 h
  exact ⟨T,fun i k ne => (g i k ne).trans (not_congr (reflected_disjoint _ _).symm)⟩

theorem reflected_groups (q : Groups u z j) : Groups u (reflected z) j :=
  ⟨q.reflexive,q.symmetric,q.transitive,fun v i k e => reflected_link (q.matchAt v i k e),q.connected⟩

theorem reflected_up (s : Up d z) : Up (backward d m) (reflected z) := by
  intro f
  have k := s f
  simp only [backward,reflected,flipPoint,Plane.det,Prod.fst_sub,Prod.snd_sub,Prod.swap] at k ⊢
  linarith only [k]

theorem reflected_ray (v : V) (f : F) :
    ray (backward d m) (reflected z) v f = flipPoint (ray d z v f) := by
  simp only [ray,backward,reflected,Prod.swap,flipPoint,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_add,Prod.snd_add]
  apply Prod.ext <;> dsimp <;> ring

theorem ccw (x y w : V2) :
    CCW (flipPoint x) (flipPoint y) (flipPoint w) ↔ CCW w y x := by
  have sign (a b : V2) : Plane.det (flipPoint a) (flipPoint b) = Plane.det b a := by
    simp only [Plane.det,flipPoint]
    ring
  simp only [CCW,sign]
  tauto

theorem reflected_fan (t : Maximal u d m) (s : Fan d z j) (q : Groups u z j) :
    Fan (backward d m) (reflected z) j := by
  intro v i k l ik kl r w
  obtain ⟨iv,lv,_⟩ := q.matchAt _ _ _ w
  obtain ⟨_,kv,_⟩ := q.matchAt _ _ _ r
  have li := q.symmetric _ _ _ w
  have bi := t.bound iv
  have bk := t.bound kv
  have bl := t.bound lv
  simp only [backward] at ik kl
  rw [reflected_ray,reflected_ray,reflected_ray,ccw]
  exact s v l k i (by omega) (by omega) (q.transitive _ _ _ _ li r) li

theorem reflected_plane (s : InPlane d z j) (q : Groups u z j) :
    InPlane (backward d m) (reflected z) j := by
  intro v w i k l r ik il ir kl kr lr x y eq a b
  rw [reflected_ray,reflected_ray,reflected_ray,ccw] at a b
  have ew : z i v = z r w := (injective eq).trans (q.matchAt _ _ _ y).2.2
  have rk := q.symmetric _ _ _ y
  obtain ⟨e,c⟩ := s v w i r l k ir il ik lr.symm kr.symm kl.symm x rk ew b.next.next a.next.next
  subst w
  exact ⟨rfl,q.transitive _ _ _ _ c rk⟩

theorem reflected_accept (t : Maximal u d m) {p : Policy} (w : Accept p d u z) :
    Accept p (backward d m) u (reflected z) := by
  obtain ⟨⟨r,q,up,s,f,x⟩,rules⟩ := w
  exact ⟨⟨r,reflected_groups q,fun a => reflected_up (up a),fun a => reverse_surface t (s a) q,
    fun a => reflected_fan t (f a) q,fun a => reflected_plane (x a) q⟩,reflected_rules rules⟩

theorem reflected_unfolds (t : Maximal u d m) {p : Policy} {x : V → V3}
    (w : Unfolds p d x u) : Unfolds p (backward d m) x u := by
  obtain ⟨D,k,r⟩ := w
  exact ⟨mirrorDevelopment D,k,reflected_accept t r⟩

end VertexDecision.FrameInvariant
