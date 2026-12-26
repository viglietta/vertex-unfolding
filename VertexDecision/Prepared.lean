import VertexDecision.Focus

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] (D : A.Parameters)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
variable {j : A.Tile} {sel : Nonroot j → Fin 3}

structure Prepared (S : A.Design sel) : Prop where
  centers : D.Centers X pos S.center
  exact : ∀ i, Profile.Exact (S.patch i)
  equal : ∀ i, (S.patch i).rates = fun _ _ => 1
  focus : D.DistinctFocus X pos S
  different : ∀ m c, (D.focus X pos S (.inr (m,c))).1 ∉ D.coords X pos S.center
  apex : ∀ c, (D.profile X pos S.center c.val (S.order c)).d (S.patch c) ∉ D.coords X pos S.center

variable {D X pos} {x : A.Tile → V2}
open Profile

def designBits (A : Pins U K R) {j : A.Tile} (sel : Nonroot j → Fin 3) :=
  Fintype.card A.Tile + Fintype.card (Belt R) + 5*Fintype.card (Ordinary A.WallIndex sel) + 6

theorem Centers.prepare_cost (g : D.Centers X pos x) (order : Ordinary A.WallIndex sel → Bool) :
    ∃ S : A.Design sel, S.center = x ∧ S.order = order ∧ D.Prepared X pos S ∧
      ∀ c, Profile.Cost (designBits A sel) (S.patch c) := by
  let F := fun i => D.profile X pos x i.val (order i)
  have fin : (D.coords X pos x).Finite := (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨p,q,u⟩ := choose_all_cost F (fun i => g.spread _ _) fin
  let S : A.Design sel := ⟨x,order,p⟩
  have marker (m : Row) (c : Ordinary A.WallIndex sel) :
      (D.focus X pos S (.inr (m,c))).1 = (F c).mark (p c) m := D.profile_mark X pos S c m
  have diff (m c) : (D.focus X pos S (.inr (m,c))).1 ∉ D.coords X pos x := by
    rw [marker]
    exact (q c).2.2.2 m
  have blank (o m c) : (D.focus X pos S (.inl o)).1 ≠ (D.focus X pos S (.inr (m,c))).1 := by
    intro e
    apply diff m c
    rw [← e,focus,old_reference]
    exact D.old_mem X pos x o
  have ub : (D.coords X pos x).ncard ≤ Fintype.card A.Tile + Fintype.card (Belt R) :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add (range_cost _) (range_cost _))
  have cost (i) : Profile.Cost (designBits A sel) (S.patch i) :=
    (q i).1.mono (by unfold designBits;omega)
  refine ⟨S,rfl,rfl,⟨g,fun i => (q i).1.exact,fun i => (q i).2.1,?_,diff,fun i => (q i).2.2.1⟩,cost⟩
  rintro (i|⟨m,c⟩) (l|⟨n,d⟩) ne
  · by_cases e : (D.focus X pos S (.inl i)).1 = (D.focus X pos S (.inl l)).1
    · rw [focus,focus,old_reference,old_reference] at e
      exact .inr (g.old i l (fun z => ne (congrArg Sum.inl z)) e)
    exact .inl e
  · exact .inl (blank i n d)
  · exact .inl (blank l m c).symm
  left
  rw [marker,marker]
  intro e
  obtain ⟨rfl,rfl⟩ := u _ _ _ _ e
  exact ne rfl

theorem Centers.prepare (g : D.Centers X pos x) (order : Ordinary A.WallIndex sel → Bool) :
    ∃ S : A.Design sel, S.center = x ∧ S.order = order ∧ D.Prepared X pos S := by
  obtain ⟨S,e,f,h,_⟩ := g.prepare_cost order
  exact ⟨S,e,f,h⟩

theorem Built.prepare {δ : ℝ → ℝ} {w : U → ℝ} {ε : ℝ} (g : D.Built X pos δ w ε)
    (sel : Nonroot j → Fin 3) :
    ∃ S : (Ordinary A.WallIndex sel → Bool) → A.Design sel,
      ∀ order, (S order).order = order ∧ D.Prepared X pos (S order) := by
  obtain ⟨x,h⟩ := g.centers_exist
  choose S _ a z using fun order : Ordinary A.WallIndex sel → Bool => h.prepare order
  exact ⟨S,fun order => ⟨a order,z order⟩⟩


end VertexDecision.Cap.Pins.Parameters
