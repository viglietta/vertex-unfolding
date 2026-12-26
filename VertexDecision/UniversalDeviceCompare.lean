import VertexDecision.UniversalDeviceKit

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

open Ten.End

theorem range (large : 10^9 ≤ u) (big : 40000 ≤ L) : Range (1/(L:ℝ)) (rate u^2) := by
  have a := Lattice.tiny large
  have b : 40000 ≤ (L:ℝ) := by exact_mod_cast big
  exact params (by linarith) a.1 (a.2.trans (by norm_num))

def comparison (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) (z : Slot)
    (i : Fin 8) (t : Build.Test) (b : Bool) : Raw u where
  rim := PhysicalCheck.plate (1/L) u z i t b
  root := Wire.seat u z i (.check t) (!b) false
  rich := PhysicalCheck.rich (range large big) _ _ _ _
  size := (PhysicalCheck.count _ _ _ _ _ _).le
  root_pin := PhysicalCheck.receiver h z i t b _

theorem receives (large : 10^9 ≤ u) (big : 40000 ≤ L) (h : 0 < u)
    (f : z.used (n+3*m)) (e : Build.code Q z i = some (.check t)) (b : Bool) :
    let l := PhysicalCheck.lead h f e b
    Cover L (axes l (PhysicalCheck.hand z i)) (read u ((route u h Q).site l))
      (PhysicalCheck.marks (1/L) u z i t b) := by
  have d := PhysicalCheck.lead_dev h f e b
  dsimp only
  rw [axes,← PhysicalCheck.hand_lead h f e b,PhysicalCheck.aligned d,
    Wire.site_eq,PhysicalCheck.socket_pos h _ d,PhysicalCheck.shape]
  have q : PhysicalCheck.leadAxis (PhysicalCheck.lead h f e b) = PhysicalCheck.panel z i b := by
    cases b <;> rfl
  have r :
      let a := Wire.onTap (PhysicalCheck.lead h f e b)
      PhysicalCheck.jack a.port.slot a.port.num (!a.left) = PhysicalCheck.jack z i b := by
    cases b <;> rfl
  rw [q,r]
  exact check_cover (by exact_mod_cast big) (range large big) (Lattice.incline_bound _ _)
    (PhysicalCheck.height_ok _ _ _) _ _

def compareKit (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (f : z.used (n+3*m)) (e : Build.code Q z i = some (.check t)) :
    Kit h L (Lattice.address f e) where
  data := comparison h large big z i t
  passive _ := rfl
  stock b x hx := PhysicalCheck.controls h (range large big) z i t b x (List.mem_append_left _ hx)
  pins _ g := (List.not_mem_nil g).elim
  accepts j := by
    rcases j with j|j <;> change Fin 1 at j <;> fin_cases j
    · exact receives large big h f e false
    exact receives large big h f e true

end VertexDecision.Universal.Device
