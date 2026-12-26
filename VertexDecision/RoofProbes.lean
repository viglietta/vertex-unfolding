import VertexDecision.CutSweep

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


open GridSweep Patch.Select

variable {q : RecipeAt A sel} [DecidableEq (Ordinary A.WallIndex sel)]

local notation "p" => 20*(n+1)
local notation "N" => planBits A sel n

theorem Matches.probes (k : D.Matches X pos q)
    (low : ∀ i, SmallRat2 p (D.low X pos 0 i))
    (stock : D.StockPlan X pos (cast2 ∘ q.centers p) (compile q p) n)
    (order : Ordinary A.WallIndex sel → Bool)
    (steps : List (Ordinary A.WallIndex sel)) (l : steps.length ≤ q.steps.length)
    (i : Ordinary A.WallIndex sel) :
    let F := q.extract p order
    let B := q.reserved p
    let prev := batch F B steps
    let u := banned F B steps prev
    let m := B.length+5*steps.length+6
    let c := 8*N+14*m+14
    c ≤ 22*N+14 ∧ (∀ y ∈ u, SmallRat c (y:ℝ)) ∧ (F i).scanned ((F i).run u) c m := by
  have l0 : p ≤ N := by unfold planBits;omega
  have t (i) : SmallRat N ((q.centers p i).1:ℝ) := (stock.center i).1
  have v (a) : SmallRat N ((q.low a).1:ℝ) := by
    have h := low a
    rw [← k.low] at h
    exact h.1.mono l0
  have m (z) : SmallRat N (q.atX p z:ℝ) := by
    rcases z with u|⟨_,(a|b)|c⟩
    · exact v _
    · exact t _
    · exact v _
    exact v _
  have known (y) (e : y ∈ q.reserved p) : SmallRat N (y:ℝ) := by
    rcases List.mem_append.mp e with left|right
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp left
      exact t a
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp right
    exact v a
  have fit (i) : (q.extract p order i).Fits N := by
    unfold Recipe.extract
    dsimp only
    split <;> exact ⟨m _,m _,m _⟩
  refine ⟨?_,scan_bound _ _ fit known steps i⟩
  rw [k.size_reserved] 
  have h := l.trans_eq k.length
  unfold planBits designBits
  omega

end VertexDecision.Cap.Pins.Parameters
