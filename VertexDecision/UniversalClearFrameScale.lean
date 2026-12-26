import VertexDecision.UniversalClearFrameWires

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

open VertexDecision.Universal.Wire (Frame)

variable {l t : Frame u h Q} {p : XY}
open scoped Pointwise

def frameHull (M : Sheet u h Q → Motion) (l : Frame u h Q) :=
  convexHull ℝ (placed (M (.inl l)) ((route u h Q).board.corners (.inl l)))

theorem frame_hull (M : Sheet u h Q → Motion) (l : Frame u h Q) :
    frameHull M l = (unit u) • convexHull ℝ (sheetArea M (.inl l)) := by
  rw [frameHull,← convexHull_smul]
  apply congrArg (convexHull ℝ)
  refine Set.Subset.antisymm (real_area M (.inl l)) ?_
  rintro _ ⟨_,⟨_,⟨p,hp,rfl⟩,rfl⟩,rfl⟩
  exact ⟨p,hp,(at_scale h _ p).symm⟩

theorem Wide.scaled (a : Wide M l t) {x y : V2} (hx : x ∈ frameHull M l)
    (hy : y ∈ frameHull M t) : unit u * (23/100) ≤ dist x y := by
  rw [frame_hull] at hx hy
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  rw [stretch h]
  exact mul_le_mul_of_nonneg_left (a hx hy) (Lattice.unit_pos h).le

theorem JoinedAt.scaled (a : JoinedAt D M l t p) (tr : Transport D M) :
    frameHull M l ∩ frameHull M t = {(M (.inl l)).go (realPt p)} := by
  rw [frame_hull,frame_hull,← at_scale h]
  change _ = {unit u • (scaledM (unit u) M (.inl l)).go (read u p)}
  rw [tr]
  have g : read u p + D.pos (owner l) ∈ convexHull ℝ (sheetArea M (.inl l)) ∩
      convexHull ℝ (sheetArea M (.inl t)) := by rw [a.2]; exact Set.mem_singleton _
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨⟨_,g.1,rfl⟩,⟨_,g.2,rfl⟩⟩)
  rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,eq⟩⟩
  obtain rfl := smul_right_injective _ (Lattice.unit_pos h).ne' eq
  have j : y ∈ convexHull ℝ (sheetArea M (.inl l)) ∩ convexHull ℝ (sheetArea M (.inl t)) :=
    ⟨hx,hy⟩
  rw [a.2,Set.mem_singleton_iff] at j
  rw [j]
  exact Set.mem_singleton _

theorem Transport.strict_frame (tr : Transport D M) (b : Bounded D (1/100)) (ne : l ≠ t) :
    (∃ v, FramePin l t v ∧ frameHull M l ∩ frameHull M t = {(M (.inl l)).go (realPt v)}) ∨
    (∀ ⦃x y⦄, x ∈ frameHull M l → y ∈ frameHull M t → unit u * (23/100) ≤ dist x y) := by
  rcases tr.frame_pairs b ne with a|⟨v,a⟩
  · exact .inr (fun _ _ x y => a.scaled x y)
  exact .inl ⟨v,a.1,a.scaled tr⟩

end VertexDecision.Universal.Distance
