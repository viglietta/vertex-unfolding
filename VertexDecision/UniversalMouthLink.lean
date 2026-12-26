import VertexDecision.UniversalMouthHinge

noncomputable section
namespace VertexDecision.Universal.Mouth
open VertexDecision.Universal.Distance (near_iff Attached scaled_pin)
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

open VertexDecision.Universal.Lattice (Member)
open VertexDecision.Universal.Lattice.Member
variable {h : 0 < u} {M : Member → Motion} {l t : V2}

theorem short (hu : 10^9 ≤ u) (f : Motion) :
    dist (f.go (read u (diag u))) (f.go 0) ≤ 1/10 := by
  have w := Lattice.tiny hu
  have atD : Lattice.At u (diag u) (rate u^2,-rate u^2) :=
    (Lattice.square_ok (Lattice.positive hu)).xy (Lattice.square_ok (Lattice.positive hu)).neg
  rw [atD.read_eq (Lattice.positive hu),← near_iff]
  have k {x : V2} (e : sq2 x = sq2 (((rate u^2,-rate u^2):V2)-0)) : Slide.Near (1/10) x := by
    simp only [Slide.Near,abs_le]
    simp [sq2,dot2] at e
    have a : rate u^4 ≤ 1/10000 := by linarith only [pow_le_pow_left₀ w.1.le w.2 4]
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> nlinarith only [e,a,sq_nonneg x.1,sq_nonneg x.2]
  exact k (Lock.Plate.world_dist f.basis _ _)

theorem joint_clear (hu : 10^9 ≤ u)
    (e : (block u (Lattice.firstTip u z)).data.rigid M)
    (move : Attached u (block u (Lattice.firstTip u z)) M l t)
    (lo : Slide.Near (1/100) l) (hi : Slide.Near (1/100) t)
    (i : Member) (b : i = .first ∨ i = .last)
    {w : XY} (hw : w ∈ keep u (Lattice.firstTip u z) i) :
    window (focus z 3+l) (focus z 3+t) i ((scaledM (unit u) M i).go (read u w)) := by
  have pos := Lattice.positive hu
  have link : (scaledM (unit u) M top).go (read u (Lattice.firstTip u z)) =
      (scaledM (unit u) M first).go (read u 0) :=
    scaled_pin pos e (i:=top) (j:=first) (v:=Lattice.firstTip u z) (w:=0) (.head _)
  rw [Distance.read_zero pos,move.1 _ (.head _),(Lattice.firstTip_ok pos z).read_eq pos] at link
  have joint : (scaledM (unit u) M first).go (read u (diag u)) =
      (scaledM (unit u) M last).go (read u 0) :=
    scaled_pin pos e (i:=first) (j:=last) (v:=diag u) (w:=0) (.tail _ (.head _))
  rw [Distance.read_zero pos] at joint
  have d := abs_le.mp ((near_iff.mpr (short hu (scaledM (unit u) M first))).2)
  have v := abs_le.mp ((near_iff.mpr (short hu (scaledM (unit u) M last))).2)
  have j := congrArg Prod.snd joint
  have f := congrArg Prod.snd link
  have a := Lattice.tiny hu
  have bnd : rate u^2 ≤ 1/10 := by linarith only [pow_le_pow_left₀ a.1.le a.2 2]
  simp only [Slide.Near,abs_le,Prod.snd_sub,Prod.snd_add,Trace.firstTip,Slide.N,
    Prod.smul_snd,smul_eq_mul,mul_one] at d v f lo hi
  rcases b with rfl|rfl <;> simp only [keep,List.mem_cons,List.not_mem_nil,or_false] at hw
  all_goals rcases hw with rfl|rfl <;> simp [window,Distance.read_zero pos] <;> constructor
  all_goals linarith only [d,v,j,f,bnd,lo,hi,sq_nonneg (rate u)]

end VertexDecision.Universal.Mouth
