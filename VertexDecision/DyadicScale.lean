import VertexDecision.DyadicProgram

namespace VertexDecision.Dyadic

structure Scale where
  H : ℚ
  L : ℚ
  M : ℚ
  t : ℚ
  ε : ℚ
  ρ : ℚ

def scale (n c : ℕ) (B : ℚ) : Scale :=
  let H := (2:ℚ)^(n+4)
  let L := (2:ℚ)^(n+5)
  let ρ := tol (3*n+6)
  let r := 2*(c:ℚ)*(4*L)
  let M := max 10000 (480*r/(6*ρ))
  let t := max (8*(B+4*L)) (2*M*r)
  let ε := min ρ (min (1/16) ((1/(1000*M))/32))
  ⟨H,L,M,t,ε,ρ⟩

theorem scale_ok (n c : ℕ) (B : ℚ) :
    let H := (2:ℝ)^(n+4)
    let L := (2:ℝ)^(n+5)
    let ρ := (2^(3*n+6):ℝ)⁻¹
    let r := 2*(c:ℝ)*(4*L)
    let M := max 10000 (480*r/(6*ρ))
    let t := max (8*((B:ℝ)+4*L)) (2*M*r)
    let ε := min ρ (min (1/16) ((1/(1000*M))/32))
    let s := scale n c B
    (s.H:ℝ) = H ∧ (s.L:ℝ) = L ∧ (s.M:ℝ) = M ∧ (s.t:ℝ) = t ∧ (s.ε:ℝ) = ε ∧ (s.ρ:ℝ) = ρ := by
  simp [scale]

end VertexDecision.Dyadic
