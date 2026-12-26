import VertexDecision.NormalRun

noncomputable section
namespace VertexDecision.Trace.Build.Skeleton
open Flare Cap Tilt
open scoped Classical

variable {U K : Type} [Fintype U] [Fintype K] [Nonempty U] (G : Skeleton U K)
variable {s : ℝ} (h : Tiny s) [DecidableEq G.Panels] [DecidableEq (G.kit h).Flag]

def inspect (r u e k : ℕ) :=
  u*(2*e+3) + r*(18+2*r + r*r + k*(r+1))

def chartCost (r u e k : ℕ) :=
  2*e*(2*(e+1)*(e+1)) + u*(3*u+1) + inspect r u e k

def chartRun (o : (G.kit h).Flag) (es : List G.Arm) (sig : Scan.Signs) (q B : ℚ) :=
  let A := G.kit h
  let step := Scan.history A.pins o es
  let C := G.punched h o.1 (fun x => (step.1 x).2.2.1)
  let M := Pins.spun C q
  let F := Scan.normalRun A.pins.owner M sig B o.1 (fun x => (step.1 x).2.1)
    (fun x => (step.1 x).2.2.2)
  ((C,M,F.1),step.2+F.2+inspect (Fintype.card A.Flag) (Fintype.card G.Panels) es.length sig.card)

theorem chartRun_ok (o : (G.kit h).Flag) (es : List G.Arm) (sig : Scan.Signs) (q B : ℚ) :
    let y := G.chartRun h o es sig q B
    y.1 = G.chart h o es sig q B ∧ y.2 ≤
      chartCost (Fintype.card (G.kit h).Flag) (Fintype.card G.Panels) es.length sig.card := by
  obtain ⟨eq,cost⟩ := Scan.history_ok (G.kit h).pins o es
  let step := Scan.pathInfo (G.kit h).pins o es
  let C := G.punched h o.1 (fun x => (step x).2.2.1)
  have z := Scan.normalRun_ok (G.kit h).pins.owner (Pins.spun C q) sig B o.1
    (fun x => (step x).2.1) (fun x => (step x).2.2.2)
  dsimp only [chartRun]
  rw [eq]
  exact ⟨congrArg (fun f => (C,Pins.spun C q,f)) z.1,
    Nat.add_le_add_right (Nat.add_le_add cost z.2) _⟩

theorem chartCost_mono {r u e k r' u' e' : ℕ} (a : r ≤ r') (b : u ≤ u') (c : e ≤ e') :
    chartCost r u e k ≤ chartCost r' u' e' k := by
  unfold chartCost inspect
  gcongr

end VertexDecision.Trace.Build.Skeleton
