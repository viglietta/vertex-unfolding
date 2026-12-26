import VertexDecision.TreeCost
import VertexDecision.ScannedFrames

noncomputable section
namespace VertexDecision
open Flare Cap Tilt
open scoped Classical

namespace Kit
variable {U K : Type} [Fintype U] [Fintype K] [Nonempty U] (A : Kit U K)
    {C : A.Flag → P2} {P : A.pins.Ancestry} {w : U → ℝ}
    {n : ℕ} {q B : ℚ} {X : Finset P2} {W : Finset ℝ}

variable [DecidableEq U] [DecidableEq A.Flag]

theorem prepare_scan (cfg : Pins.Catalog.Config X W n q B)
    (m : A.Scaled (real2 ∘ C)) (t : Pins.Prototype P C w)
    (corners : ∀ x, C x ∈ X) (width : ∀ u, w u ∈ W)
    (o : A.Flag) (p : ∀ i, A.pin i ≠ o) {task : Prop}
    (size : ∀ u, Flags.mass (A.pins.plates.uses u) ≤ 18)
    (yes : task → ∃ f, A.Placed f ∧ A.Exposed o f) (back : ∀ f, A.Placed f → task) :
    let M := Pins.spun C q
    let F := Scan.normals A.pins.owner M (Pins.Catalog.signs (X.image (spin q))) B
      P.root P.prev P.port
    (A.pins.withRoot o p).PricedData task n C M F w := by
  let Q : (A.pins.withRoot o p).Ancestry :=
    ⟨P.root,P.depth,P.prev,P.entry,P.port,P.host,P.source,P.joint,P.before⟩
  have h : Pins.Prototype Q C w := ⟨t.faces,t.incoming,t.width,t.span⟩
  obtain ⟨r,j,k⟩ := cfg.scanned h corners width
  refine ⟨size,fun i => cfg.before _ (corners i),
    fun i => cfg.after _ (corners i),fun u => cfg.width _ (width u),r,j,
    fun u => (A.pins.withRoot o p).spin_width C w q u (h.width u).2,k,?_,?_⟩
  · rintro ⟨g,ha⟩
    obtain ⟨f,e⟩ := (A.print_iff m).mp ⟨g,ha.rigid,ha.apart,ha.pin⟩
    exact back f e
  · intro ok
    obtain ⟨f,d,e⟩ := yes ok
    exact A.western m o p f d e

end Kit

end VertexDecision
