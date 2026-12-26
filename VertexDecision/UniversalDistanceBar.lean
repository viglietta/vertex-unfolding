import VertexDecision.UniversalDistancePanel

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (At read unit)
open SocketBlock (Piece)

def barMark (h : 0 < u) (long : Bool) :=
  Bar.rhombus (if long then 10000000 else 0) (u^4) (by positivity)

def barOrigin (h : 0 < u) (long : Bool) (c : V2) : Piece → V2
  | .rack _ _ => c
  | .stick => (1/2:ℝ) • read u (barMark h long).tip
  | .cap => 0

theorem pin_box (h : 0 < u) (long : Bool) :
    Box ((1/2:ℝ) • read u (barMark h long).tip) 51
      (samples u [(barMark h long).origin,(barMark h long).left,
        (barMark h long).tip,(barMark h long).right]) := by
  have pos : 0 < (u:ℝ) := by exact_mod_cast h
  have a : 1 ≤ (u:ℝ)^4 := by
    exact one_le_pow₀ (by exact_mod_cast (show (1:ℤ) ≤ u by omega))
  apply samples_box
  intro p hp
  rw [← near_iff]
  have large : (0:ℝ) < 20000000000000000000 * (u:ℝ)^4 := by positivity
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> cases long <;>
    simp [-abs_mul,Slide.Near,Lattice.read,Lattice.unit_eq,realPt,barMark,Bar.rhombus,abs_le] <;>
    repeat' apply And.intro
  all_goals field_simp
  all_goals linarith only [a]

theorem cap_box (h : 0 < u) :
    Box 0 1 (samples u [0,Bar.firstLeg (Bar.scale (u^4)),Bar.lastLeg (Bar.scale (u^4))]) := by
  have pos : 0 < (u:ℝ) := by exact_mod_cast h
  apply samples_box
  intro p hp
  rw [← near_iff]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl <;>
    norm_num [-abs_mul,Slide.Near,Lattice.read,Lattice.unit_eq,realPt,Bar.firstLeg,Bar.lastLeg,Bar.scale,
      abs_le] <;> repeat' apply And.intro
  all_goals field_simp
  all_goals norm_num

theorem rack_box {p : XY} (h : 0 < u) (c : V2) (f : At u p (c - ((0,50):V2)))
    (up : Bool) (i : Bar.Node) :
    Box c 61 (samples u ((SocketBlock.corners up i).map
      (Bar.point (Bar.scale (u^4)) (SocketBlock.center (Bar.scale (u^4)) p up)))) := by
  apply samples_box
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  obtain ⟨x,y⟩ := SocketBlock.radius up i v hv
  have e : |(v.1:ℝ)| ≤ 110000000 := by exact_mod_cast x
  have k : |(v.2:ℝ)| ≤ 110000000 := by exact_mod_cast y
  rw [abs_le] at e k
  have z : At u (SocketBlock.center (Bar.scale (u^4)) p up)
      ((c-((0,50):V2)) + (if up then ((0,100):V2) else 0)) := by
    cases up
    · simpa [SocketBlock.center] using f
    rw [At,SocketBlock.offset,smul_add]
    exact congrArg (· + _) f.real
  rw [(Lattice.barPoint z v).read_eq h,← near_iff]
  cases up <;> simp [Slide.Near,Bar.localPoint,abs_le] <;> repeat' apply And.intro
  all_goals linarith only [e,k]

theorem bar_box (h : 0 < u) (long : Bool) (z : Slot) (i : Fin 8) (k : Piece) :
    Box (barOrigin h long (focus z i) k) 61 (samples u
      ((SocketBlock.packet u h long (Lattice.focus u z i-Lattice.grid u (0,50))).data.corners k)) := by
  cases k with
  | rack up j =>
    have k : At u (Lattice.grid u (0,50)) (0,50) := by
      simpa [realPt] using Lattice.grid_ok u (0,50)
    exact rack_box h (focus z i) ((Lattice.focus_ok u z i).sub k) up j
  | stick => exact (pin_box h long).mono (by norm_num)
  | cap => exact (cap_box h).mono (by norm_num)

end VertexDecision.Universal.Distance
