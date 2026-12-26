import VertexDecision.Bounded
import VertexDecision.EmitLabels

noncomputable section
namespace VertexDecision
open Flare Cap
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 700000

theorem Cap.Pins.Priced.encode {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    {A : Pins U K R} {task : Prop} {b n : ℕ} (a : A.Priced task n)
    (c : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b) :
    ∃ P : Instance, P.restricted ∧ P.small b ∧ ETR.CoordBound P.coord (finalBits n b) ∧
      (task ↔ P.unfolds) := by
  obtain ⟨G,sel,tree,hit,_⟩ := A.plan.generate A.plates.special A.tile_count
  obtain ⟨order,chart,x,cost,hp,hs,hd,eq⟩ := a.produce_bounded c sel hit tree
  let P : Instance := ⟨A.FinalVertices sel,A.FinalFaces sel,inferInstance,inferInstance,x,
    A.plan.shellUses A.plates.special sel order chart A.foundation A.tile_count,
    A.plan.shellEdge A.plates.special sel order chart A.foundation A.tile_count⟩
  have lim : Fintype.card R ≤ 45*b := by omega
  exact ⟨P,⟨hp,hs,hd⟩,size_of_capacity A c sel,
    cost.mono (coordinateBudget.mono le_rfl lim),eq⟩

theorem bounded_formula_surface :
    ∃ n : ℕ, ∀ {V : Type} [Fintype V] [RealSystem.Enumeration V]
      {l : ℕ} (t : ETR.Formula V), RealSystem.Circuit.bits l t →
      let b := Trace.Build.budget (Fintype.card V) t.size l
      ∃ P : Instance, P.restricted ∧ P.small b ∧ ETR.CoordBound P.coord (Pins.finalBits n b) ∧
        ((∃ x, t.eval x) ↔ P.unfolds) := by
  obtain ⟨n,f⟩ := Trace.Build.first_stage
  refine ⟨n,?_⟩
  intro V _ _ l t h
  obtain ⟨_,_,data,c⟩ := f t h
  exact data.encode c

end VertexDecision
