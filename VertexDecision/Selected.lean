import VertexDecision.SelectBatch
import VertexDecision.StockPlan

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology

open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] (D : A.Parameters)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
variable {j : A.Tile} {sel : Nonroot j → Fin 3}

variable {D X pos} {S : A.Design sel} {δ : ℝ → ℝ} {w : U → ℝ} {ε h ν depth d r : ℝ}

variable {x : A.Tile → V2} {η : ℝ}

variable {n m : ℕ} {τ : A.Lift sel}

variable {s : Seeds} {h' ν' depth' d' r' : ℝ}

open Patch.Select
variable [DecidableEq (Ordinary A.WallIndex sel)]

def selected (x : A.Tile → V2) (F : Ordinary A.WallIndex sel → Input)
    (ban : List ℚ) (steps : List (Ordinary A.WallIndex sel))
    (order : Ordinary A.WallIndex sel → Bool) : A.Design sel :=
  ⟨x,order,fun i => (batch F ban steps i).read⟩

theorem Centers.selected (g : D.Centers X pos x) (order : Ordinary A.WallIndex sel → Bool)
    (data : Ordinary A.WallIndex sel → Input)
    (ok : ∀ i, D.profile X pos x i.val (order i) = (data i).read)
    (ban : List ℚ) (seen : ∀ z : ℚ, (z:ℝ) ∈ D.coords X pos x → z ∈ ban)
    (ub : ban.length ≤ Fintype.card A.Tile + Fintype.card (Belt R))
    (steps : List (Ordinary A.WallIndex sel))
    (full : ∀ i, i ∈ steps) (len : steps.length = Fintype.card (Ordinary A.WallIndex sel)) :
    let S := Parameters.selected x data ban steps order
    D.Prepared X pos S ∧ ∀ c, Profile.Cost (designBits A sel) (S.patch c) := by
  intro S
  let F := fun i => D.profile X pos x i.val (order i)
  let p := S.patch
  obtain ⟨q,u⟩ := batch_correct data ban steps full ok (fun i => g.spread _ _) seen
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
  have cost (i) : Profile.Cost (designBits A sel) (S.patch i) :=
    (q i).1.mono (by unfold designBits;omega)
  refine ⟨⟨g,fun i => (q i).1.exact,fun i => (q i).2.1,?_,diff,fun i => (q i).2.2.1⟩,cost⟩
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

theorem Centers.stock (g : D.Centers X pos x)
    (q : ∀ i, SmallRat2 (planBits A sel n) (x i))
    (input : (Ordinary A.WallIndex sel → Bool) → Ordinary A.WallIndex sel → Input)
    (ok : ∀ (o : Ordinary A.WallIndex sel → Bool) (i : Ordinary A.WallIndex sel), D.profile X pos x i.val (o i) = (input o i).read)
    (ban : List ℚ) (seen : ∀ z : ℚ, (z:ℝ) ∈ D.coords X pos x → z ∈ ban)
    (ub : ban.length ≤ Fintype.card A.Tile + Fintype.card (Belt R))
    (steps : List (Ordinary A.WallIndex sel))
    (full : ∀ i, i ∈ steps) (len : steps.length = Fintype.card (Ordinary A.WallIndex sel)) :
    D.StockPlan X pos x (fun o => Parameters.selected x (input o) ban steps o) n := by
  have k (o) := g.selected o (input o) (ok o) ban seen ub steps full len
  exact ⟨fun o => ⟨rfl,rfl,(k o).1⟩,q,fun o => (k o).2⟩

end VertexDecision.Cap.Pins.Parameters
