import VertexDecision.UniversalDistanceFit

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

open VertexDecision.Universal.Wire (Sheet route)
variable {h : 0 < u} {M : Sheet u h Q → Motion} {D : Design Q s}

theorem Routed.pins (r : Routed D M) (p : Pin (Sheet u h Q))
    (e : p ∈ (route u h Q).board.pins) :
    (M p.src).go (realPt p.left) = (M p.dst).go (realPt p.right) := by
  rcases List.mem_append.mp e with a|b
  · rcases List.mem_append.mp a with l|k
    · obtain ⟨q,f,rfl⟩ := List.mem_map.mp l
      change (M (.inl q.src)).go (realPt q.left) = (M (.inl q.dst)).go (realPt q.right)
      rw [r.frame.same (pin_owners _ f),Outlet.same _ f]
    obtain ⟨q,f,rfl⟩ := List.mem_map.mp k
    exact ((r.attached.rigid r.large r.small).mpr r.stations).1.1 q f
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp b
  exact congrArg (fun m : Motion => m.go (realPt ((route u h Q).site l))) (r.frame.seam r.attached l)

theorem Routed.welds (r : Routed D M) (p : Sheet u h Q × Sheet u h Q)
    (e : p ∈ (route u h Q).board.welds) :
    (M p.1).u = (M p.2).u ∧ (M p.1).v = (M p.2).v := by
  rcases List.mem_append.mp e with a|b
  · rcases List.mem_append.mp a with l|k
    · obtain ⟨q,f,rfl⟩ := List.mem_map.mp l
      have w := r.frame.same (weld_owners _ f)
      exact ⟨congrArg Motion.u w,congrArg Motion.v w⟩
    obtain ⟨q,f,rfl⟩ := List.mem_map.mp k
    exact ((r.attached.rigid r.large r.small).mpr r.stations).2 q f
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp b
  have w := r.frame.seam r.attached l
  exact ⟨congrArg Motion.u w,congrArg Motion.v w⟩

theorem real_area (M : Sheet u h Q → Motion) (k : Sheet u h Q) :
    placed (M k) ((route u h Q).board.corners k) ⊆ zoom (unit u) '' sheetArea M k := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨_,⟨_,⟨p,Wire.keep k _ hp,rfl⟩,rfl⟩,at_scale h _ p⟩

theorem scaled_gap {i j : Sheet u h Q} (a : Apart (sheetArea M i) (sheetArea M j)) :
    Disjoint (interior (convexHull ℝ (placed (M i) ((route u h Q).board.corners i))))
      (interior (convexHull ℝ (placed (M j) ((route u h Q).board.corners j)))) :=
  ((separation_iff _ _).mpr (zoom_apart (Lattice.unit_pos h) a)).mono
    (interior_mono (convexHull_mono (real_area M i)))
    (interior_mono (convexHull_mono (real_area M j)))

def SameRegion (i j : Sheet u h Q) :=
  ∃ g, (sheetBand i).atGroup g ∧ (sheetBand j).atGroup g

def Residual (M : Sheet u h Q → Motion) :=
  (∀ i j : Wire.Frame u h Q, i ≠ j → SameRegion (.inl i) (.inl j) →
      Apart (sheetArea M (.inl i)) (sheetArea M (.inl j))) ∧
  (∀ (i : Wire.Frame u h Q) (j : Lattice.Parts Q), SameRegion (.inl i) (.inr j) →
      Apart (sheetArea M (.inl i)) (sheetArea M (.inr j)))

theorem Routed.other (r : Routed D M) (i j : Sheet u h Q)
    (check : SameRegion i j → Apart (sheetArea M i) (sheetArea M j)) :
    Apart (sheetArea M i) (sheetArea M j) := by
  by_cases a : Disjoint (convexHull ℝ (sheetArea M i)) (convexHull ℝ (sheetArea M j))
  · exact (separation_iff _ _).mp (a.mono interior_subset interior_subset)
  exact check (r.near a)

theorem Routed.rigid (r : Routed D M) (check : Residual M) :
    (route u h Q).board.rigid M := by
  refine ⟨⟨r.pins,?_⟩,r.welds⟩
  rintro (i|i) (j|j) ne
  · exact scaled_gap (r.other _ _ (check.1 i j (fun e => ne (congrArg Sum.inl e))))
  · exact scaled_gap (r.other _ _ (check.2 i j))
  · exact (scaled_gap (r.other _ _ (check.2 j i))).symm
  exact ((r.attached.rigid r.large r.small).mpr r.stations).1.2 _ _
    (fun e => ne (congrArg Sum.inr e))

theorem routed_iff (hu : 10^9 ≤ u) (b : Bounded D (1/100)) :
    (∀ p, Service D h p) ↔ ∃ M : Sheet u h Q → Motion, Routed D M := by
  rw [combine hu b]
  constructor
  · rintro ⟨Y,a,e⟩
    exact ⟨integrate D Y, hu,b,integration _ _,a,restrict e⟩
  rintro ⟨M,r⟩
  exact ⟨M ∘ Sum.inr,r.attached,(r.attached.rigid hu b).mpr r.stations⟩

end VertexDecision.Universal.Distance
