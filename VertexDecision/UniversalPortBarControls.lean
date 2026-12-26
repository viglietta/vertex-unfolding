import VertexDecision.UniversalDistanceTight
import VertexDecision.UniversalWireJacks

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate read unit StationPart blockAt)
open SocketBlock (Piece)
open SocketBlock.Piece

set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
  {x c l t : V2} {long : Bool} {v : XY} {M : Piece → Motion}

theorem rack_vertical (b : Bool) (i : Bar.Node) :
    ∀ p ∈ SocketBlock.corners b i, -108750000 ≤ p.2 ∧ p.2 ≤ 108750000 := by
  cases b <;> cases i with
  | arm s j => cases s <;> fin_cases j <;> decide
  | _ => decide

theorem rack_height (f : Lattice.At u v (c-((0,50):V2)))
    (e : (SocketBlock.board (barMark h long) v).rigid M)
    (move : Attached u (SocketBlock.packageFor (barMark h long) v) M l t)
    (lo : Slide.Near (1/100) l) (hi : Slide.Near (1/100) t) (b : Bool) (i : Bar.Node)
    (hx : x ∈ (scaledM (unit u) M (rack b i)).go ''
      samples u ((SocketBlock.board (barMark h long) v).corners (rack b i))) :
    (c+l).2-487/8 ≤ x.2 ∧ x.2 ≤ (c+t).2+487/8 := by
  obtain ⟨_,⟨w,hw,rfl⟩,rfl⟩ := hx
  change w ∈ (SocketBlock.corners b i).map
    (Bar.point (Bar.scale (u^4)) (SocketBlock.center (Bar.scale (u^4)) v b)) at hw
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
  have z : Lattice.At u (SocketBlock.center (Bar.scale (u^4)) v b)
      ((c-((0,50):V2)) + (if b then ((0,100):V2) else 0)) := by
    cases b
    · simpa [SocketBlock.center] using f
    rw [Lattice.At,SocketBlock.offset,smul_add]
    exact congrArg (· + _) f.real
  have r : -(108750000:ℝ) ≤ q.2 ∧ (q.2:ℝ) ≤ 108750000 := by
    exact_mod_cast rack_vertical b i q hq
  rw [rack_move e move,(Lattice.barPoint z q).read_eq h]
  cases b <;> simp [Bar.localPoint,Slide.Near,abs_le] at lo hi ⊢ <;>
    constructor <;> linarith only [r,lo,hi]

theorem pin_width (h : 0 < u) (long : Bool)
    (hx : x ∈ samples u [(barMark h long).origin,(barMark h long).left,
      (barMark h long).tip,(barMark h long).right]) :
    |(x - (1/2:ℝ) • read u (barMark h long).tip).1| ≤ 1 := by
  obtain ⟨p,hp,rfl⟩ := hx
  change p ∈ [(barMark h long).origin,(barMark h long).left,
      (barMark h long).tip,(barMark h long).right] at hp
  have pos : 0 < (u:ℝ) := by exact_mod_cast h
  have a : 1 ≤ (u:ℝ)^4 := by
    exact one_le_pow₀ (by exact_mod_cast (show (1:ℤ) ≤ u by omega))
  have large : (0:ℝ) < 20000000000000000000 * (u:ℝ)^4 := by positivity
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> cases long <;>
    simp [-abs_mul,Lattice.read,Lattice.unit_eq,realPt,barMark,Bar.rhombus,abs_le] <;>
    repeat' apply And.intro
  all_goals field_simp
  all_goals linarith only [a]

theorem pin_swing (h : 0 < u) (long : Bool) (m : Motion)
    (hx : x ∈ samples u [(barMark h long).origin,(barMark h long).left,
      (barMark h long).tip,(barMark h long).right]) :
    dist (m.go x) (m.go ((1/2:ℝ) • read u (barMark h long).tip)) ≤ 52 := by
  let a := (1/2:ℝ) • read u (barMark h long).tip
  have w := pow_le_pow_left₀ (abs_nonneg _) (pin_width h long hx) 2
  have b := pin_box h long x hx
  rw [← near_iff] at b
  have y := pow_le_pow_left₀ (abs_nonneg _) b.2 2
  rw [sq_abs] at w y
  have rig : sq2 (m.go x-m.go a) = sq2 (x-a) := Lock.Plate.world_dist m.basis _ _
  change (x-a).1^2 ≤ 1^2 at w
  change (x-a).2^2 ≤ 51^2 at y
  change dist (m.go x) (m.go a) ≤ 52
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at rig w y
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
  constructor <;> apply le_of_sq_le_sq _ (by norm_num) <;> rw [sq_abs] <;>
    nlinarith only [rig,w,y,sq_nonneg ((m.go x).1-(m.go a).1),
      sq_nonneg ((m.go x).2-(m.go a).2)]

end VertexDecision.Universal.Distance
