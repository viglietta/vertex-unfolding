import VertexDecision.UniversalSweepJaw

noncomputable section
namespace VertexDecision.Universal.Sweep
open Flare Ten.End Ten.World
open Lock.Plate (StrictSide)
open Trace.Build (Leads)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option Elab.async false

variable {m : ℕ} [NeZero m] {g : Fin m → V2} {w : Fin m → ℝ}
    {b : ℝ} {T : Pose} {o : V2} {S : Set V2} {x y : V2}

variable {d δ : ℝ}

theorem raw (hd : ScalarQ d) {a b c : V2}
    (p : rational2 a) (q : rational2 b) (r : rational2 c) :
    ∀ i, rational2 (Ten.End.front d a b c i) := by
  intro i
  fin_cases i <;> simp only [Ten.End.front] <;> scalar_closure

theorem jaws (hd : ScalarQ d) (left : Bool) :
    (∀ i, rational2 (Jaw.lower d left i)) ∧
    (∀ i, rational2 ((if left then upperR d else upperL d) i)) := by
  cases left <;> constructor <;>
    simp only [Jaw.lower,upperR,upperL,jawR,jawL,Jaw.rise,Jaw.lip,ite_true,
      Bool.false_eq_true,ite_false] <;> apply raw hd <;> scalar_closure

theorem mapped (left : Bool) (p : rational2 x) : rational2 (Jaw.toBoard left x) := by
  obtain ⟨a,b⟩ := p
  cases left <;> simp only [Jaw.toBoard,ite_true,Bool.false_eq_true,ite_false] <;> scalar_closure

theorem exact_jaw (hd : ScalarQ d) (hδ : ScalarQ δ) (up left : Bool)
    (x : V2) (m : x ∈ Lock.Plate.corners (Brace.jaw d δ up left)) : rational2 x := by
  rw [Brace.jaw_corners] at m
  obtain ⟨z,v,rfl⟩ := m
  apply mapped
  obtain ⟨p,q⟩ := jaws hd left
  cases up
  · change z ∈ Set.range (Jaw.outline d δ left) at v
    obtain ⟨i,rfl⟩ := v
    exact Beam.exact_shape hd hδ p i
  change z ∈ Set.range (Jaw.upper d δ left) at v
  obtain ⟨i,rfl⟩ := v
  exact Beam.exact_shape hd hδ q i

theorem prototype (hd : ScalarQ d) (hδ : ScalarQ δ) (a : Range d δ)
    (tiny : δ ≤ 1/10000000000) (up left : Bool) :
    PatternFit (Brace.jaw d δ up left) 1 (36/25) (jawLimit up left)
      (Lens.applyTo (Brace.lip left).v) :=
  (jaw a tiny up left).1.fit (exact_jaw hd hδ up left)

end VertexDecision.Universal.Sweep
