import VertexDecision.SideScan
import VertexDecision.DyadicProgram
import VertexDecision.PinTilt

namespace VertexDecision.Scan
open Flare Cap Tilt

variable {U K R : Type} [DecidableEq U] [DecidableEq K] [DecidableEq R]
  (A : Pins U K R) (es : List K) (C : R → P2) (F : U → P2)

def swap (x : R) :=
  match es.find? (fun i => decide (A.pin (.inl i) = x ∨ A.pin (.inr i) = x)) with
  | none => x
  | some i => if A.pin (.inl i) = x then A.pin (.inr i) else A.pin (.inl i)

def hop (x : R) := swap A es (A.along x)

def advance : Plates.Belt R → Plates.Belt R
  | (x,0) => (x,1)
  | (x,1) => (x,2)
  | (x,2) => (x,3)
  | (x,3) => (hop A es x,0)

variable (all : ∀ i, i ∈ es)
include all

omit [DecidableEq U] [DecidableEq K] in
theorem swap_eq (x : R) : swap A es x = A.plates.swap x := by
  unfold swap
  split
  · next e =>
    by_contra bad
    have h (i) := mt decide_eq_true (List.find?_eq_none.mp e i (all i))
    have m : x ≠ A.plates.swap x := bad
    obtain ⟨k,u|u⟩ := A.pair _ _ m (A.plates.swap_point x).symm
    · exact h k (.inl u.1.symm)
    · exact h k (.inr u.1.symm)
  next i e =>
    have h := List.find?_some e
    simp only [decide_eq_true_eq] at h
    split
    · next t =>
      subst x
      exact (A.plates.flip (A.pin.injective.ne (by simp)) (A.joint i)).symm
    next t =>
      have hx := h.resolve_left t
      subst x
      exact (A.plates.flip (A.pin.injective.ne (by simp)) (A.joint i).symm).symm

omit [DecidableEq U] [DecidableEq K] in
theorem hop_eq : hop A es = A.plates.hop := funext fun x => swap_eq A es all (A.along x)

omit [DecidableEq U] [DecidableEq K] in
theorem advance_eq : advance A es = A.plates.march := by
  funext ⟨x,i⟩
  rcases Plates.phases i with rfl|rfl|rfl|rfl <;> try rfl
  exact Prod.ext (congrFun (hop_eq A es all) x) rfl

variable [Fintype K]

def projection (d : ℚ) (x : R) : P3 :=
  let f := fun u => Tilt.plan d (F u)
  f (A.owner x) (C x) + ∑ i,
    if onLeft A.graph es i (A.owner x) then 0
    else f (A.graph.left i) (C (A.pin (.inl i))) - f (A.graph.right i) (C (A.pin (.inr i)))

variable [Fintype U]

omit [DecidableEq R] in
theorem projection_eq (d : ℚ) (x : R) :
    projection A es C F d x =
      A.graph.place (A.firstAt C) (A.secondAt C) (fun u => Tilt.plan d (F u)) (A.owner x) (C x) := by
  have deep : Fintype.card U ≤ es.length+1 := by
    rw [← A.graph.tree_card (A.owner x) A.tree]
    have h : es.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (all i))
    rw [← Finset.card_univ,← h]
    exact Nat.add_le_add_right (List.toFinset_card_le _) _
  simp only [projection,Links.place,Links.displacement,Pins.firstAt,Pins.secondAt]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  classical
  exact if_congr (onLeft_iff A.graph es all deep i (A.owner x)) rfl rfl

omit [DecidableEq R] in
theorem projected (d : ℚ) (x : R) :
    let z := projection A es C F d x
    A.view C F d (A.point x) = real2 (Tilt.project z) ∧
    A.solid C F d (A.point x) = real3 (Tilt.compress d z) := by
  rw [projection_eq A es C F all]
  let z := A.graph.place (A.firstAt C) (A.secondAt C) (fun u => Tilt.plan d (F u)) (A.owner x) (C x)
  have e : real3 z = layout A.graph (real2 ∘ A.firstAt C) (real2 ∘ A.secondAt C) (real2 ∘ F)
      (d:ℝ) (A.owner x) (real2 (C x)) := by
    simp only [z,layout,Links.place,Links.displacement,map_add,map_sum,real_plan,Function.comp_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp [real_plan]
  rw [A.view_site,A.solid_site]
  exact ⟨congrArg Tilt.project e.symm,(actual _ _ _ _ _ _ _).symm⟩

variable [Fintype R] (rank : Plates.Belt R ≃ Fin (4*Fintype.card R))

def grid : Dyadic.Layout R (4*Fintype.card R) :=
  ⟨fun x => Tilt.project (projection A es C F 0 x),fun x => (projection A es C F 0 x).2.2,
   A.along,A.along.symm,fun x => A.along.symm (hop A es x),advance A es,rank⟩

theorem grid_ok : (grid A es C F rank).Valid A (A.view C F 0) (A.solid C F 0) := by
  have e x := projected A es C F all 0 x
  simp only [Rat.cast_zero] at e
  exact ⟨fun x => (e x).1,fun x => congrArg (fun w => w.2.2) (e x).2,rfl,rfl,
    funext (fun x => congrArg A.along.symm (congrFun (hop_eq A es all) x)),advance_eq A es all⟩

end VertexDecision.Scan
