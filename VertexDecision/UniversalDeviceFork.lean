import VertexDecision.UniversalDeviceCompare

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
open Regular (paired)
open VertexDecision.Universal.Lattice (StationPart blockAt)
variable {v : StationPart p} {k : Sheet u h Q}

def root (u : ℤ) (z : Slot) : Member → XY
  | .upperKey => Wire.forkPin u z true true
  | .lowerKey => Wire.forkPin u z false true
  | .top => Wire.forkPin u z true false
  | .low => Wire.forkPin u z false false
  | .first | .last => 0

theorem root_pin (h : 0 < u) (d : ℝ) (z : Slot) (i : Member) :
    read u (root u z i) ∈ PhysicalHinge.marks d u z i := by
  rw [PhysicalHinge.actual]
  cases i
  · exact PhysicalHinge.receiver h z true false
  · exact PhysicalHinge.receiver h z false false
  · rw [root,(Lattice.At.zero u).read_eq h]
    exact (Ten.Contact.rod_pins _ _ _).1
  · rw [root,(Lattice.At.zero u).read_eq h]
    exact (Ten.Contact.rod_pins _ _ _).1
  · exact PhysicalHinge.receiver h z true true
  exact PhysicalHinge.receiver h z false true

def hinge (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) (z : Slot) (i : Member) : Raw u where
  rim := PhysicalHinge.plate (1/L) u z i
  root := root u z i
  rich := PhysicalHinge.rich (range large big) (Lattice.tiny large) _ _
  size := by rw [PhysicalHinge.plate,PhysicalHinge.count];cases i <;> decide
  root_pin := root_pin h _ z i

theorem hinge_stock (large : 10^9 ≤ u) (big : 40000 ≤ L) (z : Slot) (i : Member)
    (x : XY) (g : x ∈ Member.keep u (Lattice.firstTip u z) i) :
    read u x ∈ convexHull ℝ (PhysicalHinge.marks (1/L) u z i) := by
  rw [PhysicalHinge.actual]
  exact PhysicalHinge.keeps large (range large big)
    (Lattice.firstTip_ok (Lattice.positive large) z) i x g

theorem fork_cover (large : 10^9 ≤ u) (big : 40000 ≤ L) (e : (Wire.onTap l).dev = .hinge) :
    let a := Wire.onTap l
    Cover L (axes l true) (read u ((route u h Q).site l))
      (PhysicalHinge.marks (1/L) u a.port.slot (PhysicalHinge.socket a.left (Wire.key l))) := by
  dsimp only
  rw [fork_axes e,Wire.site_eq,Wire.fork_end _ e]
  exact hinge_cover h (by exact_mod_cast big) (range large big) _ _ _

def hingeKit (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (f : z.used (n+3*m)) (e : Build.code Q z 3 = some .hinge) :
    Kit h L (Lattice.address f e) where
  data := hinge h large big z
  passive _ := rfl
  stock := hinge_stock large big z
  pins q g := by
    change Pin Member at q
    change read u q.left ∈ PhysicalHinge.marks (1/L) u z q.src ∧
      read u q.right ∈ PhysicalHinge.marks (1/L) u z q.dst
    rw [PhysicalHinge.actual,PhysicalHinge.actual]
    exact PhysicalHinge.pin_corner h z q g
  accepts j := by
    let a := Lattice.address f e
    rcases j with j|j <;> change Fin 2 at j <;> fin_cases j
    · exact fork_cover (u:=u) (h:=h) (Q:=Q) (l:=⟨a,.inl ⟨0,by exact Nat.zero_lt_succ _⟩⟩) large big rfl
    · exact fork_cover (u:=u) (h:=h) (Q:=Q) (l:=⟨a,.inl ⟨1,by exact Nat.lt_succ_self _⟩⟩) large big rfl
    · exact fork_cover (u:=u) (h:=h) (Q:=Q) (l:=⟨a,.inr ⟨0,by exact Nat.zero_lt_succ _⟩⟩) large big rfl
    exact fork_cover (u:=u) (h:=h) (Q:=Q) (l:=⟨a,.inr ⟨1,by exact Nat.lt_succ_self _⟩⟩) large big rfl

end VertexDecision.Universal.Device
