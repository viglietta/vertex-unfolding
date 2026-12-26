import VertexDecision.Recipe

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

variable {q : RecipeAt A sel} (m0 : D.Matches X pos q)
include m0

set_option maxRecDepth 4096 in
theorem Matches.centers (g : D.Built X pos δ w ε)
    (low : ∀ v, SmallRat2 n (D.low X pos 0 v)) :
    D.Centers X pos (cast2 ∘ q.centers n) ∧ ∀ i,
      SmallRat2 (512*(n+1)+Fintype.card A.Tile) (cast2 (q.centers n i)) := by
  let m := 24*(n+1)
  let W := D.low X pos 0
  let v (t) (i : Fin 3) := q.low (q.base (i,t))
  let y (t) := cast2 (balanced (v t 0) (v t 1) (v t 2))
  let r := q.rank
  let x (t) := ((y t).1+offsetX m (r t),(y t).2)
  have eq : cast2 ∘ q.centers n = x := by
    funext t
    exact cast_shift _ _ _
  change D.Centers X pos (cast2 ∘ q.centers n) ∧ ∀ i,
    SmallRat2 (512*(n+1)+Fintype.card A.Tile) ((cast2 ∘ q.centers n) i)
  rw [eq]
  have o := StrictBlocks.oriented (A := A) g.limit.neat.blocks.1
  have atLow (t) (i : Fin 3) : cast2 (v t i) = W (A.plan.base (i,t)) := by
    unfold v
    rw [m0.base,m0.low]
  have one (t : A.Tile) : SmallRat2 m (y t) ∧ A.plan.Central W (0,t) (y t) := by
    have h (i) : SmallRat2 n (cast2 (v t i)) := by rw [atLow]; exact low _
    have a : 0 < Cell.turn (cast2 (v t 0)) (cast2 (v t 1)) (cast2 (v t 2)) := by
      rw [atLow,atLow,atLow]
      exact o (0,t)
    have b := balanced_ok _ _ _ a (h 0) (h 1) (h 2)
    refine ⟨b.1,?_⟩
    have f : Cell.Balanced (cast2 (v t 0)) (cast2 (v t 1)) (cast2 (v t 2)) (y t) := b.2
    rw [atLow,atLow,atLow] at f
    exact f
  have inner (s : Side A.Tile) : A.plan.Central W s (y s.2) := by
    rcases s with ⟨i,t⟩
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact (one t).2
    · exact Cell.Balanced.rotate (one t).2
    exact Cell.Balanced.rotate (Cell.Balanced.rotate (one t).2)
  have k (i) := (one i).1
  have h (i) : SmallRat2 (512*(n+1)+Fintype.card A.Tile) (x i) :=
    ⟨((k i).1.add (offsetX_cost (n := m) (r i))).mono (by unfold m;omega),
      (k i).2.mono (by unfold m;omega)⟩
  have b : n ≤ m := by unfold m;omega
  refine ⟨⟨fun i => ⟨(h i).1.toRat,(h i).2.toRat⟩,?_,?_,?_⟩,h⟩
  · exact fun i j e => m0.rank (offsetX_inj (k i).1 (k j).1 (r i) (r j) e)
  · exact fun t v => offsetX_avoid (k t).1 ((low v).1.mono b) (r t)
  intro s
  have pos := offsetX_pos m (r s.2)
  change Cell.Balanced (W (A.plan.base s)) (W (A.plan.base (Cap.turn s)))
    (W (A.plan.base (prev s))) ((y s.2).1 + offsetX m (r s.2),(y s.2).2)
  exact Cell.Balanced.shifted (t := offsetX m (r s.2)) (inner s)
    ((low (A.plan.base s)).mono b) ((low (A.plan.base (Cap.turn s))).mono b)
    ((low (A.plan.base (prev s))).mono b) (k s.2) (le_of_lt pos.1) pos.2

variable [DecidableEq (Ordinary A.WallIndex sel)]

omit m0 in
def compile (q : RecipeAt A sel) (n : ℕ) (o : Ordinary A.WallIndex sel → Bool) : A.Design sel :=
  ⟨cast2 ∘ q.centers n,o,fun i => (q.scripts n o i).read⟩

theorem Matches.stock (g : D.Built X pos δ w ε)
    (c : D.Cost n) (q0 : ∀ b, SmallRat2 n (X 0 b)) (t : ∀ b, SmallRat3 n (pos 0 b)) :
    D.StockPlan X pos (cast2 ∘ q.centers (20*(n+1))) (compile q (20*(n+1))) n := by
  have h := m0.centers g (c.low q0 t)
  exact h.1.stock (fun i => (h.2 i).mono (by unfold planBits designBits;omega))
    (q.extract _) (m0.input _) (q.reserved _) (m0.contains _) (m0.size_reserved _).le
    q.steps m0.steps m0.length

end VertexDecision.Cap.Pins.Parameters
