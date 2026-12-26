import VertexDecision.UniversalPhysicalHingeClean
import VertexDecision.UniversalRead
import VertexDecision.RetreatTurn

noncomputable section
namespace VertexDecision.Universal.PhysicalHinge
open Flare Trace Trace.Build
open VertexDecision.Universal.Lattice (Member rate read unit)
open Ten Ten.Contact Ten.End
open Lock

variable {d δ s h : ℝ} {p b o l r : V2} {u : ℤ}

open Branches
open Ten.World (Pose)

def Direct (X : Pose) :=
  ∀ x y z, Plane.det (X.view y - X.view x) (X.view z - X.view x) = Plane.det (y-x) (z-x)

def shift (o : V2) : Pose := ⟨o,E,N,Lock.Plate.axes_std⟩

theorem shift_view (o x : V2) : (shift o).view x = o+x := by
  ext <;> simp [shift,Pose.view,Lock.place,E,N]

theorem shift_direct (o : V2) : Direct (shift o) := by
  intro x y z
  rw [shift_view,shift_view,shift_view,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]

def turn (o : V2) (a : Turn) : Pose :=
  ⟨o,(a.c,a.s),(-a.s,a.c),by
    constructor <;> simp only [sq2,dot2] <;> nlinarith [a.unit]⟩

theorem turn_view (o x : V2) (a : Turn) : (turn o a).view x = o+a.act x := by
  ext <;> simp [turn,Pose.view,Lock.place,Turn.act] <;> ring

theorem turn_direct (o : V2) (a : Turn) : Direct (turn o a) := by
  intro x y z
  rw [turn_view,turn_view,turn_view,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
  simpa [Turn.move] using a.oriented 0 x y z

theorem commute (a : Turn) (v z : V2) :
    a.act (Lock.Plate.footpath v z) = Lock.Plate.footpath (a.act v) z := by
  ext <;> simp [Lock.Plate.footpath,Lock.place,perp,Turn.act] <;> ring

structure FitsLink (s h : ℝ) (o p b : V2) (X : Pose) : Prop where
  direct : Direct X
  front : X.view 0 = o+p
  back : X.view (lengthVec s) = o+b
  material : X.view '' shortLink s h = (o+·) '' Lock.Plate.placed p b h

theorem turn_link (pos : 0 < s) (o : V2) (g : sq2 (p-b) = 2*s^4) :
    ∃ X, FitsLink s h o p b X := by
  have e : sq2 (b-p) = sq2 (lengthVec s) := by
    rw [length_vec,← g]
    simp [sq2,dot2]
    ring
  obtain ⟨a,m,_⟩ := Retreat.seek (by rw [length_vec]; positivity) e
  refine ⟨turn (o+p) a,turn_direct _ _,Pose.origin _,?_,?_⟩
  · rw [turn_view,m,add_assoc,add_sub_cancel]
  rw [shortLink,Lock.Plate.placed,Lock.Plate.placed,Set.image_image,Set.image_image]
  apply Set.image_congr
  intro x _
  rw [turn_view,Lock.Plate.path,zero_add,sub_zero,commute,m,Lock.Plate.path,add_assoc]

def assembly (l r : V2) (X Y : Pose) : Member → Pose
  | .top | .upperKey => shift l
  | .low | .lowerKey => shift r
  | .first => X
  | .last => Y

theorem assembly_direct {X Y : Pose} (i : Member) (x : Direct X) (y : Direct Y) :
    Direct (assembly l r X Y i) := by
  cases i <;> first | exact x | exact y | exact shift_direct _

end VertexDecision.Universal.PhysicalHinge
