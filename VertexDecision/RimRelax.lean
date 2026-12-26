import VertexDecision.DecisionClasses

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Flare Outline DiskSection FrameRecover Variants SectorOrder
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 300000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore)

local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Cut" => splitEdge A.sideLabel c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "Pt" => TrimV (Low (R:=R)) A.WallIndex A.Bottom c.sel
local notation "Face" => TrimF U A.WallIndex c.sel


local notation "Uses" => A.strip.trimUses A.sideLabel c.sel c.order
local notation "Edge" => A.strip.trimEdge A.sideLabel c.sel c.order

variable {c} {b : Batch (UnitDisk A.WallIndex c.sel)}
    {g : UnitDisk A.WallIndex c.sel → Fin 3} {W : UnitDisk A.WallIndex c.sel → V3}


local notation "ValidFaces" => Uses b.sort A.stripBase A.tile_count g
local notation "J" => Edge b.sort A.stripBase A.tile_count g
local notation "Req" => A.strip.Requests A.sideLabel Parameters.tipIndex c.sel c.order c.which

theorem UsesRims.subset {z y : Face → Pt → V2} {slots : ∀ i, Req i → Trim.Index}
    (cover : c.UsesRims ValidFaces z slots)
    (sub : ∀ x i k, RimContact ValidFaces y x i k → RimContact ValidFaces z x i k) :
    c.UsesRims ValidFaces y slots := by
  intro x
  rcases cover x with ⟨f,h⟩|⟨d,k,e,h⟩
  · exact .inl ⟨f,fun i k m => h i k (sub x i k m)⟩
  exact .inr ⟨d,k,e,fun i j m => h i j (sub x i j m)⟩

theorem SortedSeats.relaxed (seats : c.SortedSeats b g)
    {dir : Direction ValidFaces J} {frame : Frame Face Pt}
    (faith : Faithful dir frame) {p : Pt → V3}
    (sphere : PolyhedralSphere (FaceOn p ValidFaces) p ValidFaces J) :
    ∃ slots : ∀ i, Req i → Trim.Index,
      (∀ i, Function.Injective (slots i) ∧ ∀ e,
        let j := slots i e
        b.sort i (Trim.orig (g i) j) = c.rimLabel i e ∧
          b.sort i (Trim.orig (g i) (Trim.next j)) = c.rimLabel i e) ∧
      ∀ (z : Face → Pt → V2) (t : StrictTree.Tree Face) (v : Face → Pt),
      StrictTree.Fit p ValidFaces frame true t v ∅ z →
      Outline.Follows t → c.UsesRims ValidFaces z slots → JointLayout p ValidFaces J := by
  obtain ⟨f,assign,use⟩ := seats.prepare faith sphere
  refine ⟨f,assign,?_⟩
  intro z t v h paths cover
  obtain ⟨y,_,k⟩ := h.finish sphere isOpen_univ (Set.mem_univ _)
  apply use y t k.rigid (k.sign rfl) k.full paths
  apply cover.subset
  rintro x i j ⟨ne,single,out,l⟩
  refine ⟨ne,single,out,?_⟩
  have adj := ((ContactOptions.exact_iff_both _).mp k.full).2 i j ne |>.mpr
    (ContactOptions.contact_meets ⟨_,l⟩)
  rcases adj with ⟨a,rfl⟩|⟨a,rfl⟩
  · obtain ⟨r,s,e⟩ := h.meet i a
    rw [single _ r s]
    exact ⟨r,s,e⟩
  obtain ⟨r,s,e⟩ := h.meet j a
  rw [single _ s r]
  exact ⟨s,r,e.symm⟩

end
end VertexDecision.Cap.Pins.StripCore
