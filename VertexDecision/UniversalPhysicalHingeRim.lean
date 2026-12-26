import VertexDecision.UniversalPhysicalHingeRings

noncomputable section
namespace VertexDecision.Universal.PhysicalHinge
open Flare Trace Trace.Build
open VertexDecision.Universal.Lattice (Member rate read unit)
open Ten Ten.Contact Ten.End
open Lock

variable {d δ s h : ℝ} {p b o l r : V2} {u : ℤ}

open Lock.Plate (Perimeter)

def width (s : ℝ) := (Lock.delta s)^2
def rim (d s : ℝ) (o : V2) : Member → List V2
  | .top => (cycle (tipPlate d (s^2))).map (Contact.centered o (-E) (-N) (23/8-s^2))
  | .low => (cycle (tipPlate d (s^2))).map (Contact.centered (second o s) E N (23/8-s^2))
  | .upperKey => (cycle (leaf d)).map (fun x => o+hub s-x)
  | .lowerKey => (cycle (leaf d)).map (fun x => second o s-hub s+x)
  | .first | .last => (Descriptor.link.outlineAt s).map (Lock.Plate.path 0 (lengthVec s))

theorem count (d s : ℝ) (o : V2) (k : Member) :
    (rim d s o k).length = (match k with
      | .top | .low => 9
      | .upperKey | .lowerKey => 7
      | .first | .last => 8) := by
  cases k <;> rfl

theorem corners_map (P : List V2) (g : V2 → V2) :
    Lock.Plate.corners (P.map g) = g '' Lock.Plate.corners P := by
  ext x
  simp [Lock.Plate.corners]

theorem material (d s : ℝ) (o : V2) (k : Member) :
    Lock.Plate.corners (rim d s o k) = stock d s (width s) o k := by
  cases k <;> simp only [rim,corners_map,occurs] <;> rfl

theorem rich (a : Range d (s^2)) (t : Tiny s) (o : V2) (k : Member) :
    Perimeter (rim d s o k) := by
  have tip : Perimeter (cycle (tipPlate d (s^2))) := nine (pointed_strict a).1
  have key := seven (leaf_strict a)
  cases k with
  | top =>
    apply take_map tip _ (show (0:ℝ) < 1 by norm_num)
    intro x y z
    simp [Contact.centered,Lock.Plate.world,Lock.place,Lock.det,E,N]
    ring
  | low =>
    apply take_map tip _ (show (0:ℝ) < 1 by norm_num)
    intro x y z
    simp [Contact.centered,Lock.Plate.world,Lock.place,Lock.det,E,N]
  | upperKey =>
    apply take_map key _ (show (0:ℝ) < 1 by norm_num)
    intro x y z
    simp [Lock.det]
    ring
  | lowerKey =>
    apply take_map key _ (show (0:ℝ) < 1 by norm_num)
    intro x y z
    simp [Lock.det]
  | first | last =>
    have p := t.1
    apply take_map (Descriptor.ring (d:=.link) t trivial) _ (show 0 < 2*s^4 by positivity)
    intro x y z
    simp [Lock.Plate.path,Lock.Plate.footpath,Lock.place,Lock.det,perp,lengthVec]
    ring

end VertexDecision.Universal.PhysicalHinge
