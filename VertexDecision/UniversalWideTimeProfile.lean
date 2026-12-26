import VertexDecision.UniversalWideTimeFabricate

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.WideTime
open Flare Trace Trace.Build Tilt Fabric
open VertexDecision.Array (Equation)
open Decor (Weld Sound)
open Decor.Time (BaseData Job Request)
open Printer
open VertexDecision.Universal.Lattice.Time.SourceTable (scale pos scaleT)
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false



open VertexMachine.Param (Names named Maps PinsTime)
open VertexMachine.Board (Given)
variable {A B : Type} {w : A → Word} {v : B → Word} {s : A → Folio}

open Cap.Pins

theorem lower {I : Type} [Fintype I] (R : I → Prop) (d : I → ℝ) (a : ℝ)
    (p : 0 < a) (bound : ∀ i, R i → d i < a) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < a ∧ ∀ i, R i → d i < q := by
  let S := Insert.insert (0 : ℝ) ((Finset.univ.filter R).image d)
  have base : 0 ∈ S := Finset.mem_insert_self ..
  have ne : S.Nonempty := ⟨0,base⟩
  have l : S.max' ne < a := by
    have mem := S.max'_mem ne
    rcases Finset.mem_insert.mp mem with e|m
    · rw [e]; exact p
    obtain ⟨i,u,g⟩ := Finset.mem_image.mp m
    rw [← g]
    exact bound _ (Finset.mem_filter.mp u).2
  obtain ⟨q,f,h⟩ := exists_rat_btwn l
  refine ⟨q, (Finset.le_max' S _ base).trans_lt f, h,fun i hi => ?_⟩
  exact (Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩,rfl⟩))).trans_lt f

theorem rationalWidth {U K R : Type} [Fintype R] {D : Cap.Pins U K R}
    {P : D.Ancestry} {C : R → P2} {w : U → ℝ} (proto : Prototype P C w) :
    ∃ r : U → ℝ, Prototype P C r ∧ ∀ i, ScalarQ (r i) := by
  choose q pos sm hi using fun u => lower (fun i => D.touches i u)
    (fun i => |(real2 (C i)).1-(real2 (C (D.along i))).1|)
    (w u) (proto.width u).1 (fun i => proto.span i u)
  refine ⟨fun i => q i,⟨proto.faces,proto.incoming,fun u => ⟨pos u,?_⟩,
    fun i u => hi u i⟩,fun i => ⟨q i,rfl⟩⟩
  intro x e
  obtain ⟨a,b,c,d,f⟩ := (proto.width u).2 x e
  exact ⟨a,b,c,d,(sm u).trans f⟩

def shows (s : Folio) (task : Prop) :=
  task → ∃ f, s.kit.Placed f ∧ s.kit.Exposed (s.kit.turn (first s)) f

theorem availableProjection {s : Folio} {P : s.kit.pins.Ancestry}
    {C : s.kit.Flag → P2} {w : s.req.job.Post → ℝ}
    (fit : s.kit.Scaled (real2 ∘ C)) (proto : Prototype P C w)
    (size : ∀ i, (s.kit.list i).length ≤ 18)
    {task : Prop} (yes : shows s task) (back : ∀ f, s.kit.Placed f → task) :
    ∃ c : Projection s, valid c task := by
  obtain ⟨r,t,e⟩ := rationalWidth proto
  have small : ∀ b ∈ Finset.univ.image r, ScalarQ b := by
    intro b m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact e i
  obtain ⟨n,q,B,cfg⟩ := Catalog.prepare (Finset.univ.image C) (Finset.univ.image r) small
  obtain ⟨L,M,F,d,k⟩ := s.kit.prepare_cost cfg fit t
    (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
    (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
    (s.kit.turn (first s)) (free s).2 (fun i => (s.kit.sides i).trans (size i)) yes back
  exact ⟨⟨L,M,F,n⟩,d,k⟩


end VertexDecision.Universal.WideTime
