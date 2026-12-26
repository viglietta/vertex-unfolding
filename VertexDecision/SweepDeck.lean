import VertexDecision.GridTable

noncomputable section
namespace VertexDecision
open Flare Cap.Patch
variable {s : Seeds} {n N : ℕ}

theorem TwinFrame.unskew {f f' g g' : Frame} (u : TwinFrame s n f f') (v : TwinFrame s n g g')
    (h : Agrees s N) (e : 108*n+71 ≤ N) (k : Skew f' g') : Skew f g := by
  intro i
  have l := k i
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
  · exact ((u.second.coord u.third u.top u.first v.top).ne
      (Twin.zero 0) h (by omega)).mpr l
  · exact ((u.third.coord u.top u.first u.second v.top).ne
      (Twin.zero 0) h (by omega)).mpr l
  exact ((u.first.coord u.second u.third u.top v.top).ne
    (Twin.zero 0) h (by omega)).mpr l

end VertexDecision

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

open GridSweep
variable {G : Links A.Tile (Nonroot j)}


variable (z : D.SetUp X pos S h ν depth d r)
variable (o : A.plan.Overlay A.plates.special (D.low X pos d) (D.centers X pos S ν d)
  (D.lifted X pos h r d) (D.dips X pos S h ν d r) (δ d) (D.platform X pos δ S h ν d r))

local notation "P0" => D.platform X pos δ S h ν d r
local notation "F0" => deckFrame z.slots z.pr o

def Admissible (t : A.Lift sel) :=
  (∀ c i, (sheet P0 (A.plan.roof A.plates.special (chosen sel i))).atPt
      (F0 c (t c)).D ≠ 0) ∧
  ∀ c f, c ≠ f → Skew (F0 c (t c)) (F0 f (t f)) ∨ Skew (F0 f (t f)) (F0 c (t c))

set_option maxHeartbeats 35000 in
theorem TableAt.sweep {T : GridTables A sel} (data : D.TableAt X pos δ S h ν d r T)
    (rows : List (Check (Ordinary A.WallIndex sel) (Join j A.WallIndex))) (full : ∀ l, l ∈ rows)
    (steps : List (Ordinary A.WallIndex sel)) (covers : ∀ i, i ∈ steps)
    (init : Fin (A.sizeGrid sel)) [DecidableEq (Ordinary A.WallIndex sel)] :
    Admissible z o (GridSweep.sweep T.score rows init steps) :=
by
  have v := (data.legal z o).correct
  have b := grid_bounds (A := A) (sel := sel)
  have p := deck_axial z.slots z.pr o
  have q := deck_internal z.slots z.pr o
  have r := grid_columns (sel := sel) o
  have aux : 3*Fintype.card (Ordinary A.WallIndex sel) +
      Fintype.card (Join j A.WallIndex) < A.sizeGrid sel := by
    simp only [← Nat.card_eq_fintype_card] at b ⊢
    exact b
  have t := GridSweep.correct rows full v aux p q r init steps covers
  exact t

set_option maxHeartbeats 300000 in
theorem TwinRoof.paired_at [Fintype U] [Fintype K]
    (a : D.TwinRoof X pos δ S s h ν depth d r h' ν' depth' d' r' n)
    (agree : Agrees s (3000000*(n+1))) (z : D.SetUp X pos S h ν depth d r)
    (g : D.Built X pos δ w ε)
    (k : D.Aligned X pos ε d) (u : A.Upright (X d) (pos d) (δ d) w)
    (k' : D.Aligned X pos ε d') (u' : A.Upright (X d') (pos d') (δ d') w)
    (hit : A.plan.Hits G sel) (tree : G.Tree)
    {z' : D.SetUp X pos S h' ν' depth' d' r'}
    {o' : A.plan.Overlay A.plates.special (D.low X pos d') (D.centers X pos S ν' d')
      (D.lifted X pos h' r' d') (D.dips X pos S h' ν' d' r') (δ d')
      (D.platform X pos δ S h' ν' d' r')} {t : A.Lift sel} (v : Admissible z' o' t) :
    ∃ C C', D.Deck X pos δ S h ν depth d r t C ∧
      D.Deck X pos δ S h' ν' depth' d' r' t C' := by
  have o := z.toStaged.overlay g k u z.slots
  obtain ⟨up,sk⟩ := v
  refine ⟨_,_,g.deck_at z o a.prepared k u hit tree ?_ ?_,
    g.deck_at z' o' a.prepared k' u' hit tree up sk⟩
  · intro c i
    let l := A.plan.roof A.plates.special (chosen sel i)
    have tw (y) := (a.platform y).mono (by omega : 1100*(n+1) ≤ 8000*(n+1))
    have f := a.frame z.slots z.pr o z'.slots z'.pr o' c (t c)
    exact (((tw (.inr l.a)).plane (tw (.inr l.b)) (tw l.c) f.top).ne
      (Twin.zero 0) agree (by omega)).mpr (up c i)
  intro c f e
  have h (i) := a.frame z.slots z.pr o z'.slots z'.pr o' i (t i)
  exact (sk c f e).imp ((h c).unskew (h f) agree (by omega)) ((h f).unskew (h c) agree (by omega))

private theorem bound_aux (a b : ℕ) :
    (3*a+b+1)*(3*a+b)*a ≤ (3*a+b+1)^3 := by
  rw [pow_succ,pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _)) (by omega)

private theorem abstract_calls {I J : Type} [Fintype I] [Fintype J]
    (rows : List (Check I J)) (steps : List I)
    (nr : rows.length = Fintype.card (Check I J)) (ns : steps.length = Fintype.card I) :
    let n := 3*Fintype.card I + Fintype.card J + 1
    GridSweep.calls rows n steps ≤ n ^ 3 := by
  dsimp only
  rw [calls_eq,nr,ns]
  simp only [Check,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  exact bound_aux (Fintype.card I) (Fintype.card J)

set_option maxHeartbeats 25000 in
theorem grid_calls
    (rows : List (Check (Ordinary A.WallIndex sel) (Join j A.WallIndex)))
    (steps : List (Ordinary A.WallIndex sel))
    (nr : rows.length = Fintype.card (Check (Ordinary A.WallIndex sel) (Join j A.WallIndex)))
    (ns : steps.length = Fintype.card (Ordinary A.WallIndex sel)) :
    GridSweep.calls rows (A.sizeGrid sel) steps ≤ A.sizeGrid sel ^ 3 := by
  have t := abstract_calls rows steps nr ns
  simp only [← Nat.card_eq_fintype_card] at t
  unfold sizeGrid
  simp only [← Nat.card_eq_fintype_card]
  exact t

end VertexDecision.Cap.Pins.Parameters

