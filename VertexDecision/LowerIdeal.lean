import VertexDecision.LowerSafe

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Plane Slice Yard Filter _root_.Topology
open Plates hiding ground low

variable {U K R : Type} (A : Pins U K R)

theorem packed_rod (X : A.Bottom → V2) (Y : Belt R → V2) {v : Belt R} {z : A.Yard}
    (q : z ∈ A.rod v) :
    A.packed X Y z = Y v ∨ A.packed X Y z = Y (A.plates.march v) := by
  rcases q with rfl|rfl|⟨b,i,rfl⟩
  · exact .inl rfl
  · exact .inr rfl
  · cases b
    · exact .inl rfl
    · exact .inr rfl

def collapsed (X : A.Bottom → V2) := A.packed X (A.lowAt X 0)

theorem rest (X : A.Bottom → V2) (v : Belt R) :
    A.lowAt X 0 v = X (A.plates.ground v) := by simp [lowAt]

theorem rest_group (X : A.Bottom → V2) (u : U) (z : A.Yard) (k : z ∈ A.group u) :
    ∃ b, A.plates.uses u b ∧ A.collapsed X z = X b := by
  rcases k with ⟨b,h,rfl⟩|⟨x,rfl,h⟩
  · exact ⟨b,h,rfl⟩
  rcases A.packed_rod X (A.lowAt X 0) h with p|p
  · exact ⟨_,A.plates.seen x,p.trans (A.rest _ _)⟩
  · exact ⟨_,A.plates.next_use x,p.trans (A.rest _ _)⟩

theorem rest_panel (X : A.Bottom → V2) (v : Belt R) (h : v.2 ≠ 0)
    (z : A.Yard) (k : z ∈ A.panel v) :
    A.collapsed X z = X (A.plates.ground v) := by
  have e : A.plates.ground v = A.plates.ground (A.plates.march v) :=
    not_not.mp (fun m => h ((A.plates.phase _).mp m))
  rcases k with rfl|rfl|k
  · rfl
  · exact congrArg _ e.symm
  rcases A.packed_rod X (A.lowAt X 0) k with p|p
  · exact p.trans (A.rest _ _)
  · exact p.trans ((A.rest _ _).trans (congrArg _ e.symm))

variable {A} {X : A.Bottom → V2} {Y : Belt R → V2}
variable (G : A.Drawing X)

namespace Drawing
include G

theorem initial_far : A.Far (A.collapsed X) := by
  constructor
  · intro u v ne disj
    obtain ⟨n,c,l,r⟩ := G.separate _ _ ne
    refine ⟨n,c,fun z m => ?_,fun z m => ?_⟩
    · obtain ⟨b,h,e⟩ := A.rest_group X _ _ m
      rw [e]
      exact lt_of_le_of_ne (sub_nonneg.mp (l _ h).1)
        (fun k => Set.disjoint_left.mp disj h ((l _ h).2 k.symm))
    · obtain ⟨b,h,e⟩ := A.rest_group X _ _ m
      rw [e]
      exact lt_of_le_of_ne (sub_nonpos.mp (r _ h).1)
        (fun k => Set.disjoint_left.mp disj ((r _ h).2 k) h)
  · intro u v e h
    obtain ⟨x,k⟩ := A.point_onto (A.plates.ground v)
    have a : A.plates.uses (A.owner x) (A.plates.ground v) := k ▸ A.plates.seen x
    obtain ⟨n,c,l,r⟩ := G.separate u (A.owner x) (fun t => h (t.symm ▸ a))
    have t := lt_of_le_of_ne (sub_nonpos.mp (r _ a).1) (fun j => h ((r _ a).2 j))
    refine ⟨n,(c+dot2 n (X (A.plates.ground v)))/2,fun z m => ?_,fun z m => ?_⟩
    · obtain ⟨b,s,j⟩ := A.rest_group X _ _ m
      rw [j]
      linarith only [t,(l _ s).1]
    · rw [A.rest_panel _ _ e z m]
      linarith
  · intro v w u t ne
    let x := X (A.plates.ground v)
    let y := X (A.plates.ground w)
    let n := x-y
    have j : dot2 n y < dot2 n x := by
      have s : dot2 n x - dot2 n y = sq2 n := by simp [n,sq2,dot2]; ring
      exact sub_pos.mp (s.symm ▸ Compass.pos (sub_ne_zero.mpr (G.injective.ne ne)))
    refine ⟨n,(dot2 n y+dot2 n x)/2,fun z m => ?_,fun z m => ?_⟩
    · rw [A.rest_panel _ _ u _ m]
      change _ < dot2 n x
      linarith
    · rw [A.rest_panel _ _ t _ m]
      change dot2 n y < _
      linarith

theorem interior_others (inc : ∀ x, Cell.Along (A.site X x) (A.site X (A.along x)) (Y (x,0)) ∧
      Cell.Along (A.site X x) (A.site X (A.along x)) (Y (x,1))) (x : R) :
    A.SideTests (A.packed X Y) x := by
  have main (z) (m : z ∈ A.other x) :
      0 < Cell.turn (A.site X x) (A.site X (A.along x)) (A.packed X Y z) := by
    rcases m with ⟨y,h,n,k,rfl⟩ | ⟨y,h,n,m⟩
    · exact G.side _ _ h.symm n k
    have u := h.symm.trans (A.stays y).symm
    have k : 0 < Cell.turn (A.site X x) (A.site X (A.along x)) (A.site X y) ∨
        0 < Cell.turn (A.site X x) (A.site X (A.along x)) (A.site X (A.along y)) := by
      by_cases e : y = A.along x
      · subst y
        exact .inr (G.side _ _ u (A.long _) (A.plates.next_ne _))
      exact .inl (G.side _ _ h.symm n e)
    rcases A.packed_rod X Y m with e|e
    · rw [e]
      exact Compass.side_interpolate (inc y).1 (G.weak h.symm) (G.weak u) k
    · rw [e]
      exact Compass.side_interpolate (inc y).2 (G.weak h.symm) (G.weak u) k
  refine ⟨main,fun z m => ?_,fun z m => ?_⟩
  · obtain ⟨r,p,_,eq⟩ := (inc x).1
    change 0 < Cell.turn (A.site X x) (Y (x,0)) (A.packed X Y z)
    rw [eq]
    convert mul_pos p (main _ m) using 1
    simp [Cell.turn,det]; ring
  · obtain ⟨r,p,_,eq⟩ := (inc x).2.reverse
    change 0 < Cell.turn (Y (x,1)) (A.site X (A.along x)) (A.packed X Y z)
    rw [eq]
    convert mul_pos p (main _ m) using 1
    simp [Cell.turn,det]; ring

theorem safe [Fintype U] [Fintype R] :
    ∀ᶠ t : ℝ in 𝓝[>] 0, A.Safe (A.packed X (A.lowAt X t)) := by
  have k : ∀ᶠ t : ℝ in 𝓝 0, A.Far (A.packed X (A.lowAt X t)) := by
    refine G.initial_far.keep ?_
    intro v
    change ContinuousAt (fun t => A.packed X (A.lowAt X t) v) 0
    rcases v with b|v|⟨v,b,i⟩
    · exact continuousAt_const
    · change ContinuousAt (fun t => A.lowAt X t v) 0
      unfold lowAt
      fun_prop
    · change ContinuousAt (fun t => A.lowAt X t (if b then A.plates.march v else v)) 0
      unfold lowAt
      fun_prop
  filter_upwards [k.filter_mono nhdsWithin_le_nhds,G.approaches] with t p r
  exact ⟨p,G.interior_others r⟩

end Drawing
end VertexDecision.Cap.Pins
