import VertexDecision.DyadicWall

namespace VertexDecision.Dyadic
open Flare Cap Cap.Pins Cap.Plates Cap.WallLine Jet

variable {U K R : Type} {m : ℕ}

def weight (n r : ℕ) := 41*(targetCost n r+1)

namespace Layout

def speeds (g : Layout R m) (n r : ℕ) (H a : ℚ) (u : Belt R) : ℚ :=
  rate (weight n r) a (g.row n H) (g.index u)

variable [Fintype R]

noncomputable def program (g : Layout R (4*Fintype.card R)) (A : Pins U K R)
    (n : ℕ) (H a : ℚ) : A.Parameters :=
  ⟨H, (2^(bits n):ℝ)⁻¹ ^ 3, fun u => realPair (g.label n u),
    fun w => (g.speeds n (Fintype.card R) H a (A.plates.mark w):ℝ)⟩

variable {A : Pins U K R} {X : A.Bottom → V2} {pos : A.Bottom → V3}
  {n : ℕ} {g : Layout R (4*Fintype.card R)}

theorem exists_data (x : ∀ b, SmallRat2 n (X b)) (z : ∀ b, SmallRat3 n (pos b)) :
    ∃ g : Layout R (4*Fintype.card R), g.Valid A X pos := by
  choose a ha using fun i => (x (A.point i)).1.toRat
  choose b hb using fun i => (x (A.point i)).2.toRat
  choose c hc using fun i => (z (A.point i)).2.2.toRat
  have h : Fintype.card (Belt R) = 4*Fintype.card R := by simp [Belt,mul_comm]
  exact ⟨⟨fun i => (a i,b i),c,A.along,A.along.symm,A.plates.twin,A.plates.march,
      Fintype.equivFinOfCardEq h⟩,fun i => Prod.ext (ha i).symm (hb i).symm,
      fun i => (hc i).symm,rfl,rfl,rfl,rfl⟩

variable (v : g.Valid A X pos)
include v

theorem Valid.targets (x : ∀ b, SmallRat2 (2*n+1) (X b)) (d : A.Drawing X) :
    let t := (2^(bits n):ℝ)⁻¹
    let P := fun u => realPair (g.label n u)
    (∀ u, SmallRat2 (targetCost n (Fintype.card R)) (P u)) ∧
      Function.Injective (fun u => (P u).1) ∧ ∀ u, Near t (A.lowAt X t u) (P u) := by
  simp only [label,v.next,v.prev,v.pair]
  exact targets_ok x d v.site g.index.toEmbedding

theorem Valid.varied (H a : ℚ)
    (p : 0 < (a:ℝ)) (q : SmallRat (weight n (Fintype.card R)) a) :
    let P := fun u => realPair (g.label n u)
    let C := A.walls X pos (A.pick X pos H ((2^(bits n):ℝ)⁻¹ ^ 3) P) H
    let α := fun w => (g.speeds n (Fintype.card R) H a (A.plates.mark w):ℝ)
    (∀ w, (C w).Good) → (∀ w, (C w).span.1 ≠ 0) →
    (∀ w, SmallRat2 (weight n (Fintype.card R)) (C w).span) →
      (∀ w, SmallRat (16*weight n (Fintype.card R)+6*(4*Fintype.card R)+41) (α w)) ∧
      (∀ w, (C w).Regular a (α w)) ∧ Varied C α := by
  intro P C α good ne span
  let r := (A.plates.mark.trans g.index).toEmbedding
  have h (w) : Matches (g.row n H (r w)) (C w) := by
    have t := v.matches n H (A.plates.mark w)
    simp only [v.low n H] at t
    exact t
  exact Dyadic.varied C r _ h span good ne p q

end Layout
end VertexDecision.Dyadic
