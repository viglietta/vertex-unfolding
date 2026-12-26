import VertexDecision.Movement

noncomputable section
namespace VertexDecision.Trace
open Flare VertexDecision.Array Lock.Plate

variable {n m L : ℕ} {Q : Fin m → Equation (Fin n)} {s k : ℝ}
  {F W : Bodies} {v w : Node} {A : Plans} {p q : Pt}

theorem parallel (b : Board Q F W s k) (a : v.used (n+3*m)) : Parallel (body F W v) := by
  cases v with
  | main i j => exact (b.spine.body i j a.1 a.2).1
  | aux i j =>
    have t := (b.cells i a.1 j a.2).1
    exact (vertical (b.spine.body (i+1) j a.1 (Nat.le_of_lt a.2)).1 t).1

def footprint (L : ℕ) (A : Plans) (s : ℝ) (F W : Bodies) (v : Node) (p : Pt) :=
  body F W v '' (tilesOf L A v).shape s p

theorem unit (r : Scale s k) (b : Board Q F W s k) (a : v.used (n+3*m)) :
    ∀ z ∈ footprint (n+3*m) A s F W v p, Slide.Near 1 (z-moved F W v p) := by
  rintro _ ⟨x,h,rfl⟩
  rw [parallel b a x,moved,add_sub_add_right_eq_sub]
  exact (tile_square r.pos r.small h).near

theorem same_gap (diff : p ≠ q) (F W : Bodies) (v : Node) :
    let x := moved F W v p
    let y := moved F W v q
    x.1+2 ≤ y.1 ∨ y.1+2 ≤ x.1 ∨ x.2+2 ≤ y.2 ∨ y.2+2 ≤ x.2 := by
  simp only [moved,Prod.fst_add,Prod.snd_add]
  rcases distant diff with h|h|h|h
  · exact .inl (by linarith)
  · exact .inr (.inl (by linarith))
  · exact .inr (.inr (.inl (by linarith)))
  · exact .inr (.inr (.inr (by linarith)))

theorem apart_gap {x y : V2} (e : ¬ Slide.Near 79 (x-y)) :
    x.1+2 ≤ y.1 ∨ y.1+2 ≤ x.1 ∨ x.2+2 ≤ y.2 ∨ y.2+2 ≤ x.2 := by
  by_contra! h
  apply e
  simp only [Slide.Near,abs_le,Prod.fst_sub,Prod.snd_sub]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

def Packed (L : ℕ) (A : Plans) (s : ℝ) (F W : Bodies) :=
  ∀ v w : Node, v.used L → w.used L → ∀ p ∈ carrier L A v, ∀ q ∈ carrier L A w,
    (v ≠ w ∨ p ≠ q) →
    Disjoint (interior (convexHull ℝ (footprint L A s F W v p)))
      (interior (convexHull ℝ (footprint L A s F W w q)))

theorem pack (r : Scale s k) (b : Board Q F W s k) (A : Plans) :
    Packed (n+3*m) A s F W := by
  intro v w g h p x q y d
  apply boxes (unit r b g) (unit r b h)
  by_cases ne : v=w
  · subst w
    exact same_gap (d.resolve_left (not_not.mpr rfl)) F W v
  · exact apart_gap (clearance (small_steps r b) g h ne x y)

theorem formula_packed {V : Type} [Fintype V] [RealSystem.Enumeration V] (t : ETR.Formula V)
    (pos : 0 < s) (sm : s ≤ 1/10000) :
    (∃ x, t.eval x) ↔
      ∃ F W, wired (Reduction.generate t).equations F W s (s^4) ∧
        ∀ A, Packed (Reduction.generate t).side A s F W := by
  rw [real_iff t pos sm]
  constructor
  · rintro ⟨f,w,b⟩
    exact ⟨f,w,b,pack (Scale.fourth pos sm) (wired_board b)⟩
  · rintro ⟨f,w,b,_⟩
    exact ⟨f,w,b⟩

end VertexDecision.Trace
