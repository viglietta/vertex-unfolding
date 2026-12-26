import VertexDecision.LowerGroups

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Plane Slice Yard
open Plates hiding ground low

variable {U K R : Type} (A : Pins U K R)

abbrev footAt (x : R) := ground A (A.point x)
def other (x : R) : Set A.Yard := {z |
  (∃ y, A.owner y = A.owner x ∧ y ≠ x ∧ y ≠ A.along x ∧ z = A.footAt y) ∨
  (∃ y, A.owner y = A.owner x ∧ y ≠ x ∧ z ∈ A.rod (y,0))}

def footprint (u : U) := {b | A.plates.uses u b}

structure SideTests (Y : A.Yard → V2) (x : R) : Prop where
  base : ∀ z ∈ A.other x, 0 < Cell.turn (Y (A.footAt x)) (Y (A.footAt (A.along x))) (Y z)
  head : ∀ z ∈ A.other x, 0 < Cell.turn (Y (A.footAt x)) (Y (low A (x,0))) (Y z)
  tail : ∀ z ∈ A.other x, 0 < Cell.turn (Y (low A (x,1))) (Y (A.footAt (A.along x))) (Y z)

structure Rails (Y : A.Yard → V2) : Prop where
  ne : ∀ x, Y (A.footAt x) ≠ Y (A.footAt (A.along x))
  inside : ∀ x, A.SideTests Y x
  drop : ∀ x z, z ∈ A.rod (x,0) →
    Cell.turn (Y (A.footAt x)) (Y (A.footAt (A.along x))) (Y z) < 0
  left : ∀ x z, z ∈ A.rod (x,0) → z ≠ low A (x,0) →
    0 < Cell.turn (Y (A.footAt x)) (Y (low A (x,0))) (Y z)
  right : ∀ x z, z ∈ A.rod (x,0) → z ≠ low A (x,1) →
    0 < Cell.turn (Y (low A (x,1))) (Y (A.footAt (A.along x))) (Y z)
  arms : ∀ x, 0 < Cell.turn (Y (A.footAt (A.along x))) (Y (low A (A.along x,0))) (Y (low A (x,1)))
  rays : ∀ v, v.2 ≠ 0 → A.turnAround Y (A.plates.ground v) (onBelt v) (A.panel v)
  corners : A.StrictBlocks (fun v => Y (low A v))

structure Remote (Y : A.Yard → V2) : Prop where
  distant : ∀ u v, u ≠ v → Disjoint (A.footprint u) (A.footprint v) →
    Separate Y (A.group u) (A.group v)
  absent : ∀ u v, v.2 ≠ 0 → ¬A.plates.uses u (A.plates.ground v) →
    Separate Y (A.group u) (A.panel v)
  far : ∀ v w : Belt R, v.2 ≠ 0 → w.2 ≠ 0 → A.plates.ground v ≠ A.plates.ground w →
    Separate Y (A.panel v) (A.panel w)

theorem on_board {x : R} {z : A.Yard} (m : z ∈ A.board (A.owner x)) :
    z = A.footAt x ∨ z = A.footAt (A.along x) ∨ z ∈ A.other x := by
  obtain ⟨_,⟨y,h,rfl⟩,rfl⟩ := m
  by_cases e : y=x
  · exact .inl (by rw [e]; rfl)
  by_cases f : y=A.along x
  · exact .inr (.inl (by rw [f]; rfl))
  exact .inr (.inr (.inl ⟨y,h,e,f,rfl⟩))

theorem classify {x : R} {z : A.Yard} (m : z ∈ A.group (A.owner x)) :
    z = A.footAt x ∨ z = A.footAt (A.along x) ∨ z ∈ A.other x ∨ z ∈ A.rod (x,0) := by
  rcases m with k|⟨y,h,n⟩
  · exact (A.on_board k).imp_right (Or.imp_right Or.inl)
  by_cases e : y=x
  · exact .inr (.inr (.inr (e ▸ n)))
  exact .inr (.inr (.inl (.inr ⟨y,h,e,n⟩)))

variable {A} {Y : A.Yard → V2} (g : A.Rails Y)
namespace Rails
include g

theorem bars (x : R) :
    0 < Cell.turn (Y (A.footAt x)) (Y (low A (x,0))) (Y (A.footAt (A.along x))) ∧
    0 < Cell.turn (Y (low A (x,1))) (Y (A.footAt (A.along x))) (Y (A.footAt x)) := by
  constructor
  · rw [Slice.reverse]
    exact neg_pos.mpr (g.drop x _ (.inl rfl))
  · rw [Cell.rotate,Cell.rotate,Slice.reverse]
    exact neg_pos.mpr (g.drop x _ (.inr (.inl rfl)))

theorem inward (x : R) :
    A.turnAround Y (A.point (A.along x)) (x,5) (A.group (A.owner x)) := by
  refine ⟨g.arms x,?_,?_⟩
  · intro z hz
    change 0 ≤ Cell.turn (Y (A.footAt (A.along x))) (Y (low A (A.along x,0))) (Y z) ∧
      (Cell.turn (Y (A.footAt (A.along x))) (Y (low A (A.along x,0))) (Y z) = 0 →
        z = A.footAt (A.along x) ∨ z = low A (A.along x,0))
    rw [← A.stays x] at hz
    rcases A.classify hz with rfl|rfl|e|m
    · exact ⟨(Slice.start _ _).ge,fun _ => .inl rfl⟩
    · have p := (g.bars (A.along x)).1
      exact ⟨p.le,fun h => (p.ne' h).elim⟩
    · have p := (g.inside _).head _ e
      exact ⟨p.le,fun h => (p.ne' h).elim⟩
    by_cases e : z = low A (A.along x,0)
    · subst z
      exact ⟨(Slice.finish _ _).ge,fun _ => .inr rfl⟩
    have p := g.left _ _ m e
    exact ⟨p.le,fun h => (p.ne' h).elim⟩
  · intro z hz
    change 0 ≤ Cell.turn (Y (A.footAt (A.along x))) (Y z) (Y (low A (x,1))) ∧
      (Cell.turn (Y (A.footAt (A.along x))) (Y z) (Y (low A (x,1))) = 0 →
        z = A.footAt (A.along x) ∨ z = low A (x,1))
    rw [← Cell.rotate]
    rcases A.classify hz with rfl|rfl|e|m
    · have p := (g.bars x).2
      exact ⟨p.le,fun h => (p.ne' h).elim⟩
    · exact ⟨(Slice.finish _ _).ge,fun _ => .inl rfl⟩
    · have p := (g.inside _).tail _ e
      exact ⟨p.le,fun h => (p.ne' h).elim⟩
    by_cases e : z = low A (x,1)
    · subst z
      exact ⟨(Slice.start _ _).ge,fun _ => .inr rfl⟩
    have p := g.right _ _ m e
    exact ⟨p.le,fun h => (p.ne' h).elim⟩

theorem pin (u : U) (o : A.Bottom) (h : A.plates.uses u o) :
    ∃ x : R, A.owner x = u ∧ A.plates.loc (x,5) = .inr o ∧ A.turnAround Y o (x,5) (A.group u) := by
  obtain ⟨x,rfl,rfl⟩ := h
  let y := A.along.symm x
  have t : A.owner y = A.owner x := A.plates.previous x
  have e : A.along y = x := A.along.apply_symm_apply x
  have k := g.inward y
  rw [e,t] at k
  exact ⟨y,t,congrArg Sum.inr (congrArg A.point e),k⟩

theorem along {x : R} {f} (e : A.groupOf f = .inl (A.owner x)) (ne : f ≠ .inr (x,0)) :
    Separate Y (A.region f) (A.panel (x,0)) := by
  suffices Axis Y (A.region f) (A.panel (x,0)) {A.footAt x,A.footAt (A.along x)} from
    this.line (g.ne x)
  refine ⟨_,through (Y (A.footAt x)) (Y (A.footAt (A.along x))),?_,?_⟩
  · intro z h
    have t : z = A.footAt x ∨ z = A.footAt (A.along x) ∨ z ∈ A.other x := by
      rcases f with u|⟨y,i⟩
      · have a : u = A.owner x := Sum.inl.inj e
        subst u
        exact A.on_board h
      by_cases k : i=0
      · subst i
        have a : A.owner y = A.owner x := Sum.inl.inj e
        rcases h with rfl|rfl|p
        · exact A.on_board ⟨_,a ▸ A.plates.seen y,rfl⟩
        · exact A.on_board ⟨_,a ▸ A.plates.next_use y,rfl⟩
        exact .inr (.inr (.inr ⟨y,a,fun t => ne (by rw [t]),p⟩))
      · simp [groupOf,k] at e
    rcases t with rfl|rfl|m
    · exact ⟨(Slice.start _ _).ge,fun _ => by simp⟩
    · exact ⟨(Slice.finish _ _).ge,fun _ => by simp⟩
    · have k := (g.inside _).base _ m
      exact ⟨k.le,fun y => (k.ne' y).elim⟩
  · rintro z (rfl|rfl|k)
    · exact ⟨(Slice.start _ _).le,fun _ => by simp [footAt]; left; rfl⟩
    · exact ⟨(Slice.finish _ _).le,fun _ => by simp [footAt]; right; rfl⟩
    · exact ⟨(g.drop _ _ k).le,fun t => ((g.drop _ _ k).ne t).elim⟩

omit g in
theorem group_row {u : U} {f : U ⊕ Belt R} (e : A.groupOf f = .inl u) :
    f = .inl u ∨ ∃ x, f = .inr (x,0) ∧ A.owner x = u := by
  rcases f with j|⟨x,i⟩
  · exact .inl (congrArg Sum.inl (Sum.inl.inj e))
  by_cases h : i=0
  · subst i
    exact .inr ⟨_,rfl,Sum.inl.inj e⟩
  · simp [groupOf,h] at e

theorem assemble (r : A.Remote Y) : A.Cluster Y := by
  refine ⟨?_,r.absent,r.far,?_,g.inward,g.rays,g.corners⟩
  · intro u v n
    by_cases t : Disjoint (A.footprint u) (A.footprint v)
    · exact r.distant _ _ n t
    obtain ⟨o,a,b⟩ := Set.not_disjoint_iff.mp t
    obtain ⟨x,l,ux,px⟩ := g.pin u o a
    obtain ⟨y,k,vy,qy⟩ := g.pin v o b
    exact Cluster.adjacent g.corners ux vy (fun e =>
      n (l.symm.trans ((congrArg A.owner (congrArg Prod.fst e)).trans k))) px qy
  · intro u f j a b m
    rcases group_row b with rfl|⟨x,rfl,rfl⟩
    · rcases group_row a with rfl|⟨y,rfl,rfl⟩
      · contradiction
      exact (g.along b m.symm).symm
    exact g.along a m

end Rails
end VertexDecision.Cap.Pins
