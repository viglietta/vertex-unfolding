import VertexDecision.StripBuild

noncomputable section
namespace VertexDecision
open Flare Cap Cap.Outline
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000

def Instance.stripBound (P : Instance) :=
  P.valid ∧ (∀ f, Flags.mass (P.uses f) ≤ 18) ∧
    (∀ v, Flags.mass (P.adj v) ≤ 28) ∧ (∃ v, Flags.mass (P.adj v) = 28)

theorem Instance.stripBound.restricted {P : Instance} (h : P.stripBound) : P.restricted :=
  ⟨h.1,h.2.1,fun v => (h.2.2.1 v).trans (by decide)⟩

namespace Cap.Pins

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    {A : Pins U K R} {task : Prop} {b n : ℕ}

theorem strip_node_bounds (A : Pins U K R) {r : A.Tile} (sel : Nonroot r → Fin 3)
    (order : Ordinary A.WallIndex sel → Bool) (chart : Chart A.WallIndex sel)
    (x : A.FinalVertices sel → ETR.Point)
    (proof : Encodes task x
      (A.strip.shellUses A.plates.special sel order chart A.stripBase A.tile_count)
      (A.strip.shellEdge A.plates.special sel order chart A.stripBase A.tile_count)) :
    let P : Instance := ⟨A.FinalVertices sel,A.FinalFaces sel,inferInstance,inferInstance,x,
      A.strip.shellUses A.plates.special sel order chart A.stripBase A.tile_count,
      A.strip.shellEdge A.plates.special sel order chart A.stripBase A.tile_count⟩
    P.stripBound ∧ (task ↔ P.unfolds) := by
  intro P
  obtain ⟨hp,hs,_,eq⟩ := proof
  have bound (v : P.N) : Flags.mass (P.adj v) ≤ 28 := by
    rw [neighbors hp v]
    exact Few.mass.mp (A.strip_incident A.plates.special sel order chart v)
  let d : UnitDisk A.WallIndex sel := Cap.along (Cap.second A.plates.special)
  let tip : A.FinalVertices sel := .inl (.inr (d,none))
  refine ⟨⟨hp,hs,bound,tip,Nat.le_antisymm (bound tip) ?_⟩,eq⟩
  rw [neighbors hp tip]
  let f (i : DiskSection.Index) :
      {f // A.strip.shellUses A.plates.special sel order chart A.stripBase A.tile_count f tip} :=
    ⟨.inr (d,DiskMap.cap i),by
      rw [A.strip.shell_added A.plates.special sel order chart A.stripBase A.tile_count]
      exact ⟨DiskMap.tip,rfl,rfl⟩⟩
  have inj : Function.Injective f := by
    intro i j e
    exact (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (congrArg Subtype.val e))).2).2
  exact (Fintype.card_fin 28).symm.le.trans (Fintype.card_le_of_injective _ inj)

theorem Prepared.strip_encode (a : A.Prepared task 18) (c : A.Within b) :
    ∃ P : Instance, P.stripBound ∧ P.small b ∧ (task ↔ P.unfolds) := by
  obtain ⟨sel,order,chart,x,p⟩ := StripBuild.Cap.Pins.Prepared.surface a
  have h := A.strip_node_bounds sel order chart x p
  exact ⟨_,h.1,c sel,h.2⟩

theorem Priced.strip_encode (a : A.Priced task n)
    (c : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b) :
    ∃ P : Instance, P.stripBound ∧ P.small b ∧ ETR.CoordBound P.coord (finalBits n b) ∧
      (task ↔ P.unfolds) := by
  obtain ⟨G,sel,tree,hit,_⟩ := A.strip.generate A.plates.special A.tile_count
  obtain ⟨order,chart,x,cost,p⟩ := StripBuild.Cap.Pins.Priced.produce_bounded a c sel hit tree
  have h := A.strip_node_bounds sel order chart x p
  have lim : Fintype.card R ≤ 45*b := by omega
  exact ⟨_,h.1,size_of_capacity A c sel,cost.mono (coordinateBudget.mono le_rfl lim),h.2⟩

end Cap.Pins

theorem strip_formula_surface :
    ∃ n : ℕ, ∀ {V : Type} [Fintype V] [RealSystem.Enumeration V]
      {l : ℕ} (t : ETR.Formula V), RealSystem.Circuit.bits l t →
      let b := Trace.Build.budget (Fintype.card V) t.size l
      ∃ P : Instance, P.stripBound ∧ P.small b ∧ ETR.CoordBound P.coord (Pins.finalBits n b) ∧
        ((∃ x, t.eval x) ↔ P.unfolds) := by
  obtain ⟨n,f⟩ := Trace.Build.first_stage
  refine ⟨n,?_⟩
  intro V _ _ l t h
  obtain ⟨_,_,data,c⟩ := f t h
  exact data.strip_encode c

end VertexDecision
