import VertexDecision.UniversalDeviceInstall
import VertexDecision.UniversalRegularAll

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

def preset (initial : Sheet u h Q → Bool) : Sheet u h Q → Bool
  | .inl (.inr (.inr l)) => if supported l.1 then want l.1 else initial (outlet l)
  | j => initial j

theorem preset_good (initial : Sheet u h Q → Bool) (a : supported p) :
    Good (preset initial) p := by
  intro j
  exact ite_eq_left a

theorem assigned (initial : Sheet u h Q → Bool) (a : supported p) :
    Good (Bough.sense (preset initial)) p :=
  fun j => (Bough.sense_tail _ _).trans (preset_good initial a j)

theorem assigned_hinge (initial : Sheet u h Q → Bool) (e : p.val.dev = .hinge)
    (j : Leads u h p) : Bough.sense (preset initial) (outlet ⟨p,j⟩) = true := by
  rw [assigned initial (.inl e),want,e]

theorem assigned_check (initial : Sheet u h Q → Bool) (e : p.val.dev = .check t)
    (j : Leads u h p) : Bough.sense (preset initial) (outlet ⟨p,j⟩) =
      PhysicalCheck.hand p.val.port.slot p.val.port.num := by
  rw [assigned initial (.inr ⟨t,e⟩),want,e]

theorem unchanged (initial : Sheet u h Q → Bool) (a : ¬ supported p)
    (g : paired (pass h p v) k x) : preset initial k = initial k := by
  rcases passive_pair g with ⟨j,_,rfl,_⟩|⟨w,rfl⟩
  · exact ite_eq_right a
  rfl

theorem without (initial : Sheet u h Q → Bool) {j : Lattice.Parts Q}
    (a : ¬ supported j.1) (T : Fabric.Outline (route u h Q).board u (.inr j)) :
    Regular.fitsAt (preset initial) L (.inr j) T ↔ Regular.fitsAt initial L (.inr j) T := by
  constructor <;> intro f k x g z
  · rw [← unchanged initial a g]
    exact f k x g z
  rw [unchanged initial a g]
  exact f k x g z

def Bars (L : ℚ) (initial : Sheet u h Q → Bool) :=
  ∀ j : Lattice.Parts Q, ∀ b, j.1.val.dev = .bar b →
    Decor.active (u:=u) (h:=h) (.inr j) = false → ∃ T, Regular.fitsAt initial L (.inr j) T

theorem rest (p : Address Q) : ¬ supported p ↔ ∃ b, p.val.dev = .bar b := by
  unfold supported
  cases p.val.dev <;> simp

theorem heads (large : 10^9 ≤ u) (big : 40000 ≤ L) {initial : Sheet u h Q → Bool}
    (bars : Bars L initial) : Regular.Heads L (preset initial) := by
  intro j f
  by_cases a : supported j.1
  · exact ⟨_,mounted large big j a (preset_good initial a)⟩
  obtain ⟨b,e⟩ := (rest j.1).mp a
  obtain ⟨T,g⟩ := bars j b e f
  exact ⟨T,(without initial a T).mpr g⟩

theorem heads_iff (large : 10^9 ≤ u) (big : 40000 ≤ L) (initial : Sheet u h Q → Bool) :
    Regular.Heads L (preset initial) ↔ Bars L initial := by
  refine ⟨?_,heads large big⟩
  intro s j b e f
  obtain ⟨T,g⟩ := s j f
  exact ⟨T,(without initial ((rest j.1).mpr ⟨b,e⟩) T).mp g⟩

theorem frame_stations (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (initial : Sheet u h Q → Bool) (k : Sheet u h Q) (f : Decor.active k = false)
    (a : ∀ j, k = .inr j → supported j.1) :
    ∃ T, Regular.fitsAt (Bough.sense (preset initial)) L k T := by
  cases k with
  | inl v => exact Regular.pass big (preset initial) v f
  | inr j => exact ⟨_,mounted large big j (a j rfl) (assigned initial (a j rfl))⟩

end VertexDecision.Universal.Device
