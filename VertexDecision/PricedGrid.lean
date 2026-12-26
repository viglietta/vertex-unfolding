import VertexDecision.GridCompute

namespace VertexDecision.Scan
open Flare Cap Cap.Pins Cap.Pins.Parameters Tilt

structure Bundle (R : Type) where
  head : Dyadic.Scale
  offset : ℚ
  target : Plates.Belt R → P2
  rate : Plates.Belt R → ℚ

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
variable [DecidableEq U] [DecidableEq K] [DecidableEq R]

def compile (A : Pins U K R) (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    (C M : R → P2) (F : U → P2) (n b : ℕ) : Bundle R :=
  let h := baseBits n b
  let c := Fintype.card U + 212*Fintype.card R - 74
  let s := Dyadic.scale h c (radius (Fintype.card U) C)
  let N := 1500*(h+Fintype.card R+Fintype.card U+1)
  let g := grid A (order k) M F (numbering r)
  ⟨s,Dyadic.tol (Jet.bits N)^3,g.label N,g.speeds N (Fintype.card R) s.H s.ε⟩

noncomputable def Bundle.parameters (b : Bundle R) (A : Pins U K R) : A.Parameters :=
  ⟨b.head.H,b.offset,fun u => real2 (b.target u),fun w => b.rate (A.plates.mark w)⟩

open scoped Classical
set_option synthInstance.maxSize 16384

variable {A : Pins U K R} {task : Prop} {n b : ℕ} {C M : R → P2} {F : U → P2} {w : U → ℝ}
variable {j : A.Tile}

set_option maxHeartbeats 650000 in
theorem compile_ok (data : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b)
    (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K)) (sel : Nonroot j → Fin 3) :
    let T := compile A r k C M F n b
    let p := T.head
    let D := T.parameters A
    D.Tuned (A.view M F) (A.solid M F) Tilt.scale w sel (A.radius (real2 ∘ C))
      p.L p.M p.t p.ε p.ρ ∧ D.TuneCost (fixedBits n b) p.L p.M p.t p.ε p.ρ := by
  intro T p D
  let h := baseBits n b
  let N := 1500*(h+Fintype.card R+Fintype.card U+1)
  let z := grid A (order k) M F (numbering r)
  have x (i : A.Bottom) := data.position (SmallRat.zero 0) i
  have t := PricedData.tree_base (A := A) (n := n) capacity 0 (by decide)
  have e : SmallRat h (radius (Fintype.card U) C) := by
    rw [radius_eq A]
    exact data.radius.mono (PricedData.radius_base (n:=n) capacity)
  have a := tune_grid data.upright sel (fun i => (x i).1.mono t)
    (fun i => (x i).2.mono t) (fun u => (data.width u).mono ((Nat.le_add_right n 5).trans
      (baseBits_low _ _))) e (grid_ok A (order k) M F (order_all k) (numbering r))
  rw [count A sel] at a
  have eq : D = z.program A N p.H p.ε := by
    unfold D Bundle.parameters
    have d : (T.offset:ℝ) = ((2^(Jet.bits N):ℝ)⁻¹)^3 := by
      change ((Dyadic.tol (Jet.bits N)^3:ℚ):ℝ) = _
      rw [Rat.cast_pow,Dyadic.tol_cast]
    rw [d]
    rfl
  rw [eq,← radius_eq A]
  obtain ⟨good,priced⟩ := a
  exact ⟨good,priced.mono ((tuneBits_mono le_rfl (by omega) (by omega)).trans (Nat.le_add_left _ _))⟩

end VertexDecision.Scan
