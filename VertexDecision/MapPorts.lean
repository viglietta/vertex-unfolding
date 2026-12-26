import VertexDecision.Facing
import VertexDecision.CoreFaces
import VertexDecision.RimBank

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare WallLine Outline Patch Filter _root_.Topology Separation
open scoped Classical
open Plates DiskSection
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1100000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    {D : A.Parameters} {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
    {δ : ℝ → ℝ} {w : U → ℝ} {B L M ε ρ t h ν depth d r : ℝ}
    {j : A.Tile} {sel : Nonroot j → Fin 3} {S : A.Design sel}
    {G : Links A.Tile (Nonroot j)} {τ : A.Lift sel} {C : Cladding A.WallIndex sel}
local notation "Markers" => UnitDisk A.WallIndex sel
local notation "Joint" => SurfaceE A.WallIndex sel
local notation "V" => D.platform X pos δ S h ν d r
local notation "Floor" => joined S.order (pos d) V C
local notation "RimAt" => rimPos sel (assign (pos d) V C)
local notation "Cut" => splitEdge A.plates.special sel

variable {v : Apex A} {order : Ordinary A.WallIndex sel → Bool} {η : ℝ}
    {which : Ordinary A.WallIndex sel → Row → Bool → Bool}

local notation "PinsAt" => armPin order C which (pos d) v
local notation "J" => joined order (pos d) v C

omit [Fintype K] [Fintype U] in
theorem port_eq (deck : A.plan.Decked A.plates.special sel order v C)
    (c : Ordinary A.WallIndex sel) (m : Row) (b : Bool) :
    PinsAt (Patch.tag m c,b) = C.loc c (port m b (which c m b)) := by
  have eq : request (r := j) (P := A.WallIndex) (Patch.tag m c) b =
      .inr (.inr ((m,b),c)) := by
    rcases (by decide : ∀ i : Row, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) m with
      rfl|rfl|rfl|rfl|rfl <;> rfl
  change topPos v C (.inr (A.plan.assigned A.plates.special tipIndex sel order which (Patch.tag m c) b)) = _
  rw [assigned,eq,A.plan.clipped_vertex]
  exact deck.on_stamp _ _

theorem copy_row (deck : A.plan.Decked A.plates.special sel order v C)
    (c : Ordinary A.WallIndex sel) (m : Row)
    (t : CopyAt η (cells (C.loc c) m)
      (C.loc c (port m false (which c m false))) (C.loc c (port m true (which c m true)))) :
    CopyAt η (J (Shell.filler (Patch.tag m c)))
      (PinsAt (Patch.tag m c,false)) (PinsAt (Patch.tag m c,true)) := by
  rw [port_eq deck,port_eq deck]
  change CopyAt η (J (topIndex sel (.inr (m,c)))) _ _
  unfold joined assign
  rw [A.plan.roof_eq,deck.cell_face]
  exact t

def simpleIndex (k : Join j A.WallIndex) : SurfaceE A.WallIndex sel :=
  match k with
  | .inl e => Cap.along (Cap.interior e)
  | .inr p => Cap.along (Cap.first p)

theorem copy_join (a : Facing A sel order v C η) (k : Join j A.WallIndex) :
    CopyAt η (J (Shell.filler (simpleIndex (sel := sel) k)))
      (PinsAt (simpleIndex k,false)) (PinsAt (simpleIndex k,true)) := by
  have e : Shell.filler (U := U) (simpleIndex (sel := sel) k) = topIndex sel (.inl k) := by
    cases k <;> rfl
  rw [e]
  unfold joined assign
  rw [A.plan.roof_eq]
  cases k with
  | inl x => exact (a.1 (.inl x)).swap
  | inr p => exact a.1 (.inr p)

theorem Facing.supports (a : Facing A sel order v C η)
    (deck : A.plan.Decked A.plates.special sel order v C)
    (m : D.Attached X pos δ h r d v)
    (g : D.Built X pos δ w ε) (k : D.Aligned X pos ε d) (u : A.Upright (X d) (pos d) (δ d) w)
    (safe : ∀ j, WallLine.Safe (D.frame X pos d j) (δ d) (D.rate j) h r ε)
    (n : 32*ε ≤ η) :
    ∃ which : Ordinary A.WallIndex sel → Row → Bool → Bool, ∀ e : SurfaceE A.WallIndex sel,
      e ≠ splitEdge A.plates.special sel →
      CopyAt η (J (Shell.filler e)) (armPin order C which (pos d) v (e,false))
        (armPin order C which (pos d) v (e,true)) := by
  choose z t using a.2
  refine ⟨z,?_⟩
  intro e ne
  have fin : Branches.FiniteFace (J (Shell.filler e)) :=
    (Set.finite_range (assign (pos d) v C)).subset (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩)
  rcases e with (((i|p)|p)|(i|i|i))|(i|i)
  · exact copy_join a (.inl i)
  · exact copy_join a (.inr p)
  · exact m.ordinary g k u safe n p (fun e => ne (by rw [e];rfl)) fin
  · exact copy_row deck i 0 (t _ _)
  · exact copy_row deck i 1 (t _ _)
  · exact copy_row deck i 2 (t _ _)
  · exact copy_row deck i 3 (t _ _)
  exact copy_row deck i 4 (t _ _)

end VertexDecision.Cap.Pins.Parameters
