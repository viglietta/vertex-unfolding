import Bridge.Net
import ConvexUnfolding.Nets.Tables.SaturationArithmetic

namespace Bridge.Census
open SingleCut ConvexUnfolding

theorem saturated {bits : Complexity.Word} {m : Nat} {a : Masks.Mask m}
    (ok : valid .weak bits a = true)
    {M : MaskAdapter.Mesh} (parsed : BinaryTarget.parseMesh bits = some M)
    (N patch ports : Nat) (guards bases : List Nat)
    (faces : M.faces.length = 1798 + 2*N)
    (partition : (hinges a).count true = patch + ports + guards.sum + bases.sum)
    (gnum : guards.length = 13) (bnum : bases.length = 3)
    (pcap : patch ≤ 2*N) (rcap : ports ≤ 36)
    (gcap : ∀ n ∈ guards, n ≤ 135) (bcap : ∀ n ∈ bases, n ≤ 2) :
    patch = 2*N ∧ ports = 36 ∧ (∀ n ∈ guards, n = 135) ∧ (∀ n ∈ bases, n = 2) := by
  obtain ⟨mesh,h,_,hc,_⟩ := (net_iff Rat .weak _ _).mp ok
  rw [parsed] at h
  cases Option.some.inj h
  apply SectionK.Saturation.edge_saturation N patch ports guards bases gnum bnum pcap rcap gcap bcap
  omega

end Bridge.Census
