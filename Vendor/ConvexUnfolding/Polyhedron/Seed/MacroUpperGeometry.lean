module

public import ConvexUnfolding.Polyhedron.Seed.MacroUpperPoints

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
The unchanged macro's twelve upper facets have unit physical normals and both
plane incidences at every ordinary parameter where its actual divisions are
valid. All sixteen circle steps and every point solve are literal matches. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroUpperGeometry
open ConvexUnfolding.RationalArea
open CircuitPattern MacroPointwisePrimitives MacroPrimitiveSoundness
  MacroPrimitiveData MacroUpperPlanes MacroUpperPoints MacroSeedFacets
open MacroCircuitData (program)

/-- Full ordinary-parameter geometry of the actual upper list, together with
its six fixed rim heights. The only domain premise is validity of actual
inverse instructions, subsequently derived from the body certificate. -/
theorem upper_geometry (s : Rat) (V : Nat → Rat)
    (hL : Layout program (s*s) V) (hR : Regular V) :
    (∀ f, f∈upperFacets V → PlaneGood s f) ∧
    (vector V p3).z= -1 ∧ (vector V p4).z= -1 ∧ (vector V p5).z= -1 ∧
    (vector V p6).z= -1 ∧ (vector V p7).z= -1 ∧ (vector V p8).z= -1 := by
  have hL0 := horizontal0_geometry s V hL
  have hH0 := horizontal1_geometry s V hL
  have hH1 := horizontal2_geometry s V hL
  have hp9 := point9_incidence (s*s) V hL hR
  have hp8 := point8_incidence (s*s) V hL hR
  have hp6 := point6_incidence (s*s) V hL hR
  have hp3 := point3_incidences (s*s) V hL hR
  have hp4 := point4_incidences (s*s) V hL hR
  have hp5 := point5_incidences (s*s) V hL hR
  have hp7 := point7_incidences (s*s) V hL hR
  have hL29 := tangent_common (vector V n9) (vector V p0) (vector V p2) (vector V p9) hL0.2 hp9
  have hc0 := checked_circle program s V hL c0_edge c0_seed c0_out p9 p2 c0_T
    circle0_checked circle0_edge_checked hL0.1 hL29
  have hG3 := checked_circle program s V hL c1_edge c1_seed c1_out p9 p2 c1_T
    circle1_checked circle1_edge_checked hc0.1 hc0.2
  have hc2 := checked_circle program s V hL c2_edge c2_seed c2_out p9 p0 c2_T
    circle2_checked circle2_edge_checked hL0.1 hp9
  have hS := checked_circle program s V hL c3_edge c3_seed c3_out p9 p0 c3_T
    circle3_checked circle3_edge_checked hc2.1 hc2.2
  have hG398 := tangent_common (vector V n10) (vector V p2) (vector V p9) (vector V p8) hG3.2 hp8.1
  have hc4 := checked_circle program s V hL c4_edge c4_seed c4_out p8 p9 c4_T
    circle4_checked circle4_edge_checked hG3.1 hG398
  have hG4 := checked_circle program s V hL c5_edge c5_seed c5_out p8 p9 c5_T
    circle5_checked circle5_edge_checked hc4.1 hc4.2
  have hc6 := checked_circle program s V hL c6_edge c6_seed c6_out p3 p0 c6_T
    circle6_checked circle6_edge_checked hS.1 hp3.1
  have hG0 := checked_circle program s V hL c7_edge c7_seed c7_out p3 p0 c7_T
    circle7_checked circle7_edge_checked hc6.1 hc6.2
  have hc8 := checked_circle program s V hL c8_edge c8_seed c8_out p6 p1 c8_T
    circle8_checked circle8_edge_checked hH1.1 hp6.1
  have hG1 := checked_circle program s V hL c9_edge c9_seed c9_out p6 p1 c9_T
    circle9_checked circle9_edge_checked hc8.1 hc8.2
  have hH014 := tangent_common (vector V n3) (vector V p0) (vector V p1) (vector V p4) hH0.2 hp4.2.1
  have hc10 := checked_circle program s V hL c10_edge c10_seed c10_out p4 p1 c10_T
    circle10_checked circle10_edge_checked hH0.1 hH014
  have hO1 := checked_circle program s V hL c11_edge c11_seed c11_out p4 p1 c11_T
    circle11_checked circle11_edge_checked hc10.1 hc10.2
  have hc12 := checked_circle program s V hL c12_edge c12_seed c12_out p8 p2 c12_T
    circle12_checked circle12_edge_checked hG3.1 hp8.1
  have hG2 := checked_circle program s V hL c13_edge c13_seed c13_out p8 p2 c13_T
    circle13_checked circle13_edge_checked hc12.1 hc12.2
  have hH126 := tangent_common (vector V n6) (vector V p1) (vector V p2) (vector V p6) hH1.2 hp6.1
  have hc14 := checked_circle program s V hL c14_edge c14_seed c14_out p6 p2 c14_T
    circle14_checked circle14_edge_checked hH1.1 hH126
  have hO2 := checked_circle program s V hL c15_edge c15_seed c15_out p6 p2 c15_T
    circle15_checked circle15_edge_checked hc14.1 hc14.2
  refine ⟨?_,hp3.2.2,hp4.2.2,hp5.2.2,hp6.2,hp7.2.2,hp8.2⟩
  intro f hf
  simp only [upperFacets,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact vertical_face s V hL
  · exact ⟨hG0.1,hG0.2,hp4.1⟩
  · exact ⟨hS.1,hS.2,hp3.1⟩
  · exact ⟨hH0.1,hp4.2.1,hH0.2⟩
  · exact ⟨hG1.1,hp5.1,hG1.2⟩
  · exact ⟨hO1.1,hO1.2,hp5.2.1⟩
  · exact ⟨hH1.1,hp6.1,hH1.2⟩
  · exact ⟨hG2.1,hp7.1,hG2.2⟩
  · exact ⟨hO2.1,hO2.2,hp7.2.1⟩
  · exact ⟨hL0.1,hL29,tangent_symm (vector V n9) (vector V p0) (vector V p2) hL0.2⟩
  · exact ⟨hG3.1,hp8.1,hG3.2⟩
  · exact ⟨hG4.1,hG4.2,hp3.2.1⟩

end ConvexUnfolding.SectionC.MacroUpperGeometry
