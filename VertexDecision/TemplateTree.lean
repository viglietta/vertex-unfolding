import VertexDecision.SocketAxis
import VertexDecision.Entrances

noncomputable section
namespace VertexDecision
open Flare Cap Tilt Lock.Plate
open scoped Classical

variable {U K : Type} [Fintype U] [Fintype K] [Nonempty U]

theorem Kit.from_axes (A : Kit U K) (w : U → ℝ) (b : U → V2 → ℝ)
    (budget : A.Budgets w b) (P : A.pins.Ancestry)
    (q : ∀ u, ∀ x ∈ Lock.Plate.corners (A.list u), rational2 x)
    (axes : ∀ u, ∃ v, Lens.Fits (A.list u) (A.scale u) (w u) (b u) v ∧
      (u ≠ P.root → Trace.Build.Leads v (P.entry u).2.val (Lock.Plate.corners (A.list u)))) :
    ∃ c, A.Scaled (real2 ∘ c) ∧ Pins.Prototype P c w := by
  choose v f t using axes
  let F := fun u => Lens.applyTo (v u)
  refine ⟨_,A.prototype w b P F budget ?_ (fun u => (f u).fit (q u))⟩
  intro u ne x a d
  have k : (P.entry u).2.val ∈ Lock.Plate.corners (A.list u) := by
    have e : (P.entry u).1 = u := P.host u
    have r := (P.entry u).2.property
    exact Eq.mp (congrArg (fun i => (P.entry u).2.val ∈ Lock.Plate.corners (A.list i)) e) r
  unfold F Lens.applyTo
  rw [Lens.convert (Lens.exact_lens (f u).1 (q u _ k)),
      Lens.convert (Lens.exact_lens (f u).1 (q u x a))]
  exact t u ne x a d

namespace Trace.Build.Skeleton
variable (G : Skeleton U K) {s : ℝ}

theorem layout (h : Tiny s) (q : ScalarQ s) (p : G.Proper) (a : ∀ u, (G.kind u).exact) :
    ∃ (P : (G.kit h).pins.Ancestry) (c : (G.kit h).Flag → P2), (G.kit h).Scaled (real2 ∘ c) ∧ Pins.Prototype P c (sizeAt G.kind s) := by
  obtain ⟨u⟩ := ‹Nonempty U›
  obtain ⟨P,r⟩ := G.root_main h u
  refine ⟨P,(G.kit h).from_axes _ _ (G.budgets h p) P (sheet_exact q a) ?_⟩
  rintro (v|t)
  · by_cases e : Sum.inl v = P.root
    · obtain ⟨z,b⟩ := Descriptor.unrooted h q (G.valid v)
      exact ⟨z,b,fun ne => (ne e).elim⟩
    obtain ⟨w,ok,m⟩ := G.main_entry h P r v e
    obtain ⟨z,b,y⟩ := Descriptor.atSocket h q (G.valid v) w ok
    rw [m] at y
    exact ⟨z,b,fun _ => y⟩
  · refine ⟨_,tag_fits h q,fun _ => ?_⟩
    rw [(G.tag_entry h P r t).1]
    exact tag_leads h

end Trace.Build.Skeleton
end VertexDecision
