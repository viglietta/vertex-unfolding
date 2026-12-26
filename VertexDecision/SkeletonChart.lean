import VertexDecision.ScanPrepare
import VertexDecision.PlateScan

noncomputable section
namespace VertexDecision.Trace.Build.Skeleton
open Flare Cap Tilt
open scoped Classical

variable {U K : Type} [Fintype U] [Fintype K] [Nonempty U] (G : Skeleton U K)
variable {s k : ℝ} (h : Tiny s) [DecidableEq G.Panels] [DecidableEq (G.kit h).Flag]

def chart (o : (G.kit h).Flag) (es : List G.Arm) (sig : Scan.Signs) (q B : ℚ) :=
  let A := G.kit h
  let step := Scan.pathInfo A.pins o es
  let C := G.punched h o.1 (fun x => (step x).2.2.1)
  let M := Pins.spun C q
  let F := Scan.normals A.pins.owner M sig B o.1 (fun x => (step x).2.1) (fun x => (step x).2.2.2)
  (C,M,F)

theorem chart_ok {task : Prop} {n : ℕ} {q B : ℚ}
    (cfg : Pins.Catalog.Config (Library.points k s) (Library.widths s) n q B)
    (r : ScalarQ s) (p : G.Proper) (a : ∀ u, (G.kind u).exact)
    (m : ∀ u, G.kind u ∈ Library.kinds k)
    (o : (G.kit h).Flag) (free : ∀ i, (G.kit h).pin i ≠ o)
    {u : U} (start : o.1 = .inl u)
    (yes : task → ∃ f, (G.kit h).Placed f ∧ (G.kit h).Exposed o f)
    (back : ∀ f, (G.kit h).Placed f → task)
    (es : List G.Arm) (all : ∀ e, e ∈ es) :
    let T := G.chart h o es (Pins.Catalog.signs ((Library.points k s).image (Tilt.spin q))) q B
    ((G.kit h).pins.withRoot o free).PricedData task n T.1 T.2.1 T.2.2 (sizeAt G.kind s) := by
  let A := G.kit h
  obtain ⟨P,root,eq⟩ := Scan.rooted A.pins o es all
  have t : P.root = .inl u := Eq.trans root start
  obtain ⟨scaled,prot,corners⟩ := G.punched_ok h r p a m P t
  have ready := A.prepare_scan cfg scaled prot corners (Library.width_inside G.kind s)
    o free (G.bounded h) yes back
  have same : Scan.pathInfo A.pins o es =
      (fun x => (P.depth x,P.prev x,P.entry x,P.port x)) := funext fun x => (eq x).symm
  have root' : o.1 = P.root := root.symm
  unfold chart
  dsimp only
  rw [same,root']
  exact ready

end VertexDecision.Trace.Build.Skeleton
