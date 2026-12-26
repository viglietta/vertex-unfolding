import VertexDecision.SurfaceAssembly

noncomputable section
namespace VertexDecision
open Flare Cap
open scoped Classical
set_option synthInstance.maxSize 16384

structure Instance where
  N : Type
  F : Type
  nodes : Fintype N
  panels : Fintype F
  coord : N → ETR.Point
  uses : F → N → Prop
  adj : N → N → Prop

attribute [instance] Instance.nodes Instance.panels

def Instance.valid (P : Instance) :=
  PolyhedralSphere (FaceOn (ETR.spatial ∘ P.coord) P.uses)
    (ETR.spatial ∘ P.coord) P.uses P.adj

def Instance.unfolds (P : Instance) :=
  ∃ d : Development (FaceOn (ETR.spatial ∘ P.coord) P.uses), d.connected

def Instance.restricted (P : Instance) :=
  P.valid ∧ (∀ f, Flags.mass (P.uses f) ≤ 18) ∧ (∀ v, Flags.mass (P.adj v) ≤ 164)

def Instance.small (P : Instance) (b : ℕ) :=
  Fintype.card P.F + 330489 ≤ 543784*b ∧ Fintype.card P.N + 185670 ≤ 305505*b

theorem Cap.Pins.Prepared.encode {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    {A : Pins U K R} {task : Prop} {b : ℕ} (a : A.Prepared task 18)
    (c : A.Within b) :
    ∃ P : Instance, P.restricted ∧ P.small b ∧ (task ↔ P.unfolds) := by
  obtain ⟨sel,order,chart,x,hp,hs,hd,eq⟩ := a.surface
  let P : Instance := ⟨A.FinalVertices sel,A.FinalFaces sel,inferInstance,inferInstance,x,
    A.plan.shellUses A.plates.special sel order chart A.foundation A.tile_count,
    A.plan.shellEdge A.plates.special sel order chart A.foundation A.tile_count⟩
  exact ⟨P,⟨hp,hs,hd⟩,c sel,eq⟩

theorem formula_surface {V : Type} [Fintype V] [RealSystem.Enumeration V]
    {l : ℕ} (t : ETR.Formula V) (h : RealSystem.Circuit.bits l t) :
    ∃ P : Instance, P.restricted ∧ P.small (Trace.Build.budget (Fintype.card V) t.size l) ∧
      ((∃ x, t.eval x) ↔ P.unfolds) := by
  obtain ⟨_,f⟩ := Trace.Build.first_stage
  obtain ⟨_,_,data,c⟩ := f t h
  exact data.prepared.encode (Pins.size_of_capacity _ c)

end VertexDecision
