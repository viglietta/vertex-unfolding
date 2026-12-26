import VertexDecision.DeckFrame

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice
open scoped Classical
set_option maxHeartbeats 160000

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3} {δ : ℝ → ℝ}
variable {j : A.Tile} {sel : Nonroot j → Fin 3} {S : A.Design sel}
variable {h ν depth d r : ℝ} {τ : A.Lift sel}

local notation "P" => D.platform X pos δ S h ν d r
local notation "F" => D.facePlan X pos δ S h ν d r τ
local notation "L" => A.plan.arranged A.plates.special sel S.order
variable (s : ∀ i, Small (D.rate i) h r) (pr : 0 < r)
variable (o : A.plan.Overlay A.plates.special (D.low X pos d) (D.centers X pos S ν d)
  (D.lifted X pos h r d) (D.dips X pos S h ν d r) (δ d) (D.platform X pos δ S h ν d r))

include s pr in
theorem above_platform (i : Fin (A.sizeGrid sel)) (x : Corner (Belt R) A.Tile A.WallIndex) :
    (P x).2.2 < D.upperLine h r + nudgeHeight i r := by
  apply lt_of_le_of_lt _ (lt_add_of_pos_right _ (nudge_range i pr).1)
  rcases x with y|y
  · exact (line_lt s).le
  exact (high_range s y).2

def deckFrame (c : Ordinary A.WallIndex sel) (i : Fin (A.sizeGrid sel)) : Patch.Frame :=
  (S.patch c).mount (a := P (.inr (L c).a)) (b := P (.inr (L c).b)) (c := P (L c).c)
    (o.orient c.val (S.order c)) (above_platform s pr i _) (above_platform s pr i _)
    (above_platform s pr i _)

theorem deck_internal (c : Ordinary A.WallIndex sel) (i : Fin (A.sizeGrid sel)) :
    (deckFrame s pr o c i).Internal :=
  Pattern.internal .. 

theorem deck_raised (c : Ordinary A.WallIndex sel) (i : Fin (A.sizeGrid sel)) :
    (deckFrame s pr o c i).Raised :=
  Pattern.raised _ _ _ _ _

theorem deck_axial (c : Ordinary A.WallIndex sel) :
    Vertical (fun i => (deckFrame s pr o c i).D) :=
  ⟨fun _ _ => rfl,nudge_injective pr _⟩

theorem sheet_graph {V T B : Type} {v : Corner V T B → V3} {a : Triangle V T B}
    (h : signed (flatPlan v) (a.order false) ≠ 0) : (sheet v a).c ≠ 0 := h

include o in
theorem grid_columns (i : Join j A.WallIndex) :
    (sheet P (A.plan.roof A.plates.special (chosen sel i))).c ≠ 0 :=
  sheet_graph (v := P) (a := A.plan.roof A.plates.special (chosen sel i))
    (o.orient (chosen sel i) false)

private theorem nextCount (x : ℕ) : x < x + 1 := Nat.lt_succ_self x

set_option maxHeartbeats 35000 in
theorem grid_bounds : 3 * Fintype.card (Ordinary A.WallIndex sel) + Fintype.card (Join j A.WallIndex)
    < A.sizeGrid sel := by
  unfold sizeGrid
  exact nextCount (3 * Fintype.card (Ordinary A.WallIndex sel) + Fintype.card (Join j A.WallIndex))

set_option maxHeartbeats 160000 in
theorem deck_grid :
    ∃ τ : A.Lift sel,
      (∀ c i, (sheet P (A.plan.roof A.plates.special (chosen sel i))).atPt
        (deckFrame s pr o c (τ c)).D ≠ 0) ∧
      ∀ c f, c ≠ f → Skew (deckFrame s pr o c (τ c)) (deckFrame s pr o f (τ f)) ∨
        Skew (deckFrame s pr o f (τ f)) (deckFrame s pr o c (τ c)) :=
  choose_grid (deckFrame s pr o)
    (fun i => sheet P (A.plan.roof A.plates.special (chosen sel i)))
    grid_bounds (deck_axial s pr o) (deck_internal s pr o) (grid_columns o)

variable (ct : r < 1/4)

def panels (depth : ℝ) (τ : A.Lift sel) : Cladding A.WallIndex sel where
  frame c := deckFrame s pr o c (τ c)
  cuts c := (D.facePlan X pos δ S h ν d r τ c).stagedCuts ⟨r,pr,ct.trans (by norm_num)⟩
  rates c := (D.facePlan X pos δ S h ν d r τ c).clipRate r (S.patch c).rates
  depth _ := depth

theorem panels_rim (c : Ordinary A.WallIndex sel) (m : Row) (i : Fin 3) :
    (panels s pr o ct depth τ).loc c (.inr (m,i)) = D.realPoint X pos δ S h ν depth d r τ (.inr (m,c)) i :=
  (F c).tip_frame ⟨r,pr,ct.trans (by norm_num)⟩
    (f := deckFrame s pr o c (τ c)) rfl rfl rfl rfl (S.patch c).rates depth (.inr (m,i))

end VertexDecision.Cap.Pins.Parameters
