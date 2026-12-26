import VertexDecision.UniversalBeamCap

noncomputable section
namespace VertexDecision.Universal.Beam
open Flare Ten.End
open PhysicalHinge (cycle occurs take_map nine ten)
open Lock.Plate (Perimeter)
open Supply.Bank (edge input)
open VertexDecision.Universal.Lattice (At read unit rate)
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option Elab.async false
variable {d δ : ℝ} {u : ℤ} {h : 0 < u}

theorem exact_bend {x y : V2} {a b : ℝ} (hx : rational2 x) (hy : rational2 y)
    (ha : ScalarQ a) (hb : ScalarQ b) : rational2 (Ten.End.bend a x y b) := by
  obtain ⟨p,q⟩ := hx
  obtain ⟨s,t⟩ := hy
  unfold Ten.End.bend
  scalar_closure

theorem exact_shape {n m : ℕ} [NeZero n] {f : Fin n → V2} {c : Fin m → Index n}
    (hd : ScalarQ d) (hδ : ScalarQ δ) (hf : ∀ i, rational2 (f i)) (i : Fin m) :
    rational2 (shape d δ f c i) := by
  unfold shape Ten.End.expand
  apply exact_bend (hf _) (hf _)
  · unfold H τ
    scalar_closure
  generalize (c i).2 = j
  fin_cases j <;> simp only [frac,τ] <;> scalar_closure

namespace Cap

theorem rational (hd : ScalarQ d) (hδ : ScalarQ δ) (x : V2)
    (m : x ∈ Lock.Plate.corners (hat d δ)) : rational2 x := by
  rw [image] at m
  obtain ⟨i,rfl⟩ := m
  have f : ∀ i, rational2 (triangle i) := by intro j; fin_cases j <;> simp only [triangle] <;> scalar_closure
  obtain ⟨x,y⟩ := exact_shape (c:=pendant) hd hδ f i
  unfold mark reset
  scalar_closure

theorem prototype (hd : ScalarQ d) (hδ : ScalarQ δ) (a : Range d δ) (t : δ ≤ 1/10^10) :
    PatternFit (hat d δ) 1 (7/50) budget (Lens.applyTo ray) :=
  (fits a t).fit (rational hd hδ)

end Cap

end VertexDecision.Universal.Beam
