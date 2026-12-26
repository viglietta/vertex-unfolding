import VertexDecision.UniversalWideWorks
import VertexDecision.UniversalStationTimeHinge
import VertexDecision.UniversalStationTimeCheck
import VertexDecision.UniversalSweepExact

noncomputable section
namespace VertexDecision.Universal.Room
open Flare Trace Trace.Build Tilt
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read rate unit Member LeadsOf Address StationPart blockAt)
open Wire (Sheet route)
open Ten.World (Pose)
open Ten.End Ten.Contact
open Travel (Profile Broad)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {z : Slot} {i : Fin 8} {t : Build.Test} {b up : Bool}
    {xs : List V2} {d s δ w : ℝ} {j : Member} {x y p v : V2} {T : Pose}
    {r : Device.Raw u} {large : 10^9 ≤ u} {big : 40000 ≤ L}

def Accurate (xs : List V2) := ∀ x ∈ Lock.Plate.corners xs, rational2 x

theorem exact_data {ps : List P2} (e : ps.map real2 = xs) : Accurate xs := by
  subst xs
  intro x f
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp f
  exact ⟨⟨q.1,rfl⟩,⟨q.2,rfl⟩⟩

theorem hinge_data (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) (z : Slot) (j : Member) :
    Accurate (Device.hinge h large big z j).centered :=
  exact_data (StationTime.hinge_ok h large big z j).1

theorem check_data (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) (z : Slot) (i : Fin 8)
    (t : Build.Test) (b : Bool) : Accurate (Device.comparison h large big z i t b).centered :=
  exact_data (StationTime.check_ok h large big z i t b).1

theorem entry {c : V2 → ℝ} (a : Accurate xs) (f : Lens.Fits xs 1 w c v)
    (p : x ∈ Lock.Plate.corners xs) (e : Leads v x (Lock.Plate.corners xs)) :
    ∃ g, PatternFit xs 1 w c g ∧ Travel.First xs g x := by
  refine ⟨Lens.applyTo v,f.fit a,?_⟩
  intro y q n
  rw [Lens.applyTo,Lens.convert (Lens.exact_lens f.1 (a _ p)),Lens.applyTo,
    Lens.convert (Lens.exact_lens f.1 (a _ q))]
  exact e y q n

theorem entered {c : V2 → ℝ} {P : Profile xs} (a : Accurate xs) (f : Lens.Fits xs 1 w c v)
    (p : x ∈ Lock.Plate.corners xs) (e : Leads v x (Lock.Plate.corners xs))
    (size : P.width = w) (cap : P.limit = c) : P.can x := by
  rw [Profile.can,size,cap]
  exact entry a f p e

theorem center {S : Set V2} (r : Device.Raw u) (T : Pose)
    (k : Lock.Plate.corners r.rim = embed T (read u r.root) 1 '' S) :
    Lock.Plate.corners r.centered = embed T 0 1 '' S := by
  rw [r.range,k,Set.image_image]
  apply Set.image_congr
  intro y _
  simp only [Device.Raw.move,Device.Raw.origin,embed,zero_add,neg_add_cancel_left]

theorem incoming (r : Device.Raw u) :
    atCorner r.origin (unit u)⁻¹ r.root = 0 := neg_add_cancel _

theorem zero_embed (T : Pose) : embed T 0 1 0 = 0 := by simp [embed,Lock.place]

end VertexDecision.Universal.Room
