import VertexDecision.UniversalDeviceProfile

noncomputable section
namespace VertexDecision.Universal.Device
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (rate read unit LeadsOf Address Leads Parts Member)
open Wire (Sheet Frame route)
open Ten.World (Pose)
open Lock.Plate (Perimeter)
open scoped Classical
set_option synthInstance.maxSize 16384

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u} {p : Address Q}
    {l : LeadsOf u h Q} {i : Fin 8} {z : Slot} {t : Build.Test} {L : ℚ} {x : XY}
open Ten.End Ten.Contact
open Lock (E N)
open PhysicalHinge (leaf socket)
variable {d r δ : ℝ}

def key (d : ℝ) (i : Fin 7) := leaf d i + ((0,7/8):V2)

theorem key_cover (big : 40000 ≤ r) (a : Range (1/r) δ) (T : Pose) (p : V2) :
    Cover r T p (embed T p 1 '' Set.range (key (1/r))) := by
  have k := PhysicalHinge.leaf_strict a
  have g : CCW (key (1/r)) := by
    intro i j m n
    simpa [key] using k.turns i j m n
  have f : Foot (1/r) (key (1/r)) := by
    refine ⟨⟨g,?_,by decide⟩,by decide,by decide,?_,?_,?_,?_,?_,?_⟩
    · rw [Set.ncard_range_of_injective (g.distinct (by decide))]
      simp
    all_goals norm_num [key,leaf,Narrow.profile,Prod.ext_iff]
    all_goals ring
  refine f.covers big (by norm_num [key,leaf,Narrow.profile]) (by norm_num [key,leaf,Narrow.profile])
    (b:=21/25+7/8) (by norm_num) (subset_convexHull _ _ ⟨5,?_⟩) T p
  simp [key,leaf]

def vertical (up : Bool) : Pose :=
  if up then ⟨0,-E,-N,Lock.Plate.axes_neg Lock.Plate.axes_std⟩
  else ⟨0,E,N,Lock.Plate.axes_std⟩

def body (d δ : ℝ) (k : Bool) : Set V2 :=
  if k then Set.range (key d) else Set.range (tipPlate d δ)

theorem hinge_shape (h : 0 < u) (z : Slot) (d : ℝ) (up k : Bool) :
    PhysicalHinge.marks d u z (socket up k) =
      embed (vertical up) (read u (Wire.forkPin u z up k)) 1 '' body d (rate u^2) k := by
  have t : Lattice.LR u (Lattice.fortieths u 35) (7/8) := by
    convert Lattice.fortieths_ok u 35 using 1
    norm_num
  have a := (Lattice.eight_ok u).xy t
  have f := Lattice.focus_ok u z 3
  have p := Lattice.firstTip_ok h z
  have q := Lattice.second_ok h p
  have t := (Lattice.LR.zero u).xy (Lattice.reach_ok h)
  rw [PhysicalHinge.actual]
  cases up <;> cases k <;> simp only [PhysicalHinge.sheet,Wire.forkPin,PhysicalHinge.socket,PhysicalHinge.stock,
    PhysicalHinge.above,PhysicalHinge.below,ite_true,ite_false,Bool.false_eq_true,
    (f.sub a).read_eq h,(f.add a).read_eq h,(p.add t).read_eq h,(q.sub t).read_eq h,
    body,vertical,mobile,tipAt,← Set.range_comp]
  all_goals
    apply congrArg Set.range
    funext x
    ext <;> simp [embed,Ten.Contact.centered,Lock.Plate.world,Lock.place,E,N,key,second,firstTip,hub,Slide.N]
  all_goals ring

theorem hinge_cover (h : 0 < u) (big : 40000 ≤ r) (a : Range (1/r) (rate u^2))
    (z : Slot) (up k : Bool) :
    Cover r (vertical up) (read u (Wire.forkPin u z up k))
      (PhysicalHinge.marks (1/r) u z (socket up k)) := by
  rw [hinge_shape h]
  cases k
  · exact tip_cover big a _ _
  exact key_cover big a _ _

end VertexDecision.Universal.Device
