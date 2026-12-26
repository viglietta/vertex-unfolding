import VertexDecision.Endmost

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Plane Separation DiskSection Branches
open scoped Classical

namespace Blueprint

variable (g : Blueprint) {H ε : ℝ}

def coreEdges (x : Socket) := squeeze3 0 (g.raw 0 (base x))

theorem first_edges (h : g.High H) (p : 0 < ε) (e : Endmost g)
    (a : |g.A.2.2-g.C.2.2| < ε*|g.A.1-g.C.1|)
    (n : Function.Injective (fun m => (g.mark m).1)) :
    Parallel g.coreEdges ε := by
  have z : (g.X 0).1 ≠ (g.Z 0).1 := n.ne (a₁ := 0) (a₂ := 2) (by decide)
  have u : g.U.1 ≠ g.V.1 := n.ne (a₁ := 1) (a₂ := 3) (by decide)
  have x : (g.X 0).1 ≠ (g.Y 0).1 := n.ne (a₁ := 0) (a₂ := 4) (by decide)
  have y : (g.Y 0).1 ≠ (g.Z 0).1 := n.ne (a₁ := 4) (a₂ := 2) (by decide)
  have hu : g.U.2.2 = H := h.at_mark 1
  have hv : g.V.2.2 = H := h.at_mark 3
  have hx : (g.X 0).2.2 = H := h.at_mark 0
  have hy : (g.Y 0).2.2 = H := h.at_mark 4
  have hz : (g.Z 0).2.2 = H := h.at_mark 2
  have sub (a b : V3) : squeeze3 0 a - squeeze3 0 b = squeeze3 0 (a-b) := by
    simp [squeeze3]
  have straight {a b c d : V3} (s : (b.1-a.1)*(d.1-c.1) < 0)
      (ha : a.2.2 = H) (hb : b.2.2 = H) (hc : c.2.2 = H) (hd : d.2.2 = H) :
      Nearly ε (squeeze3 0 b - squeeze3 0 a) (squeeze3 0 d - squeeze3 0 c) := by
    rw [sub,sub]
    exact Nearly.level s (sub_eq_zero.mpr (hb.trans ha.symm))
      (sub_eq_zero.mpr (hd.trans hc.symm)) p
  obtain ⟨f,t⟩ := g.ends e z
  refine ⟨?_,straight t h.a h.b hu h.a,?_,?_⟩
  · rcases f with s|s
    · left
      change Nearly ε (squeeze3 0 g.A - squeeze3 0 g.C)
        (squeeze3 0 (g.Z 0) - squeeze3 0 (g.X 0))
      rw [sub,sub]
      exact Nearly.collapse s a (sub_eq_zero.mpr (hz.trans hx.symm))
    exact .inr (straight s h.a hu hx hz)
  · rcases g.middle_signs u with s|s
    · exact .inl (straight s hu hv hv hy)
    exact .inr (straight s hx hu hu hv)
  rcases g.last_signs x z y with s|s
  · exact .inl (straight s hz hx hy hz)
  exact .inr (straight s hy hz hx hy)

theorem core_edges (rates : Rates) :
    (g.scale 0).tip rates 0 0 = g.coreEdges := by
  funext i
  rcases i with i|⟨m,j⟩
  · exact g.scale_raw _ _ _
  simp [coreEdges,tip,mix,base,scale_raw]

end Blueprint

end VertexDecision.Cap.Patch
