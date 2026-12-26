import VertexDecision.UniversalAwningHub


noncomputable section
namespace VertexDecision.Universal.Awning
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Wire (Sheet route)
open VertexDecision.Universal.Lattice (unit read)
open VertexDecision.Universal.Distance (Block Rail Box)
open Ten.World (Pose)
open Ten.Opening (Roof)
open scoped Classical
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {v w : Distance.Block Q} {e f : Rail u h Q}
    {x : XY} {p q : Pt} {i k : Sheet u h Q}


theorem bounds {δ : ℝ} (s : Regular.Small δ) (b : Regular.Mask) :
    Box 0 (7/8) (Regular.area δ b) := by
  intro z k
  change z ∈ Regular.region δ (b 0) (b 1) (b 2) (b 3) at k
  rcases Regular.mem.mp k with l|⟨y,l,rfl⟩|⟨y,l,rfl⟩|⟨y,l,rfl⟩
  all_goals
    obtain ⟨a,b,c,d⟩ := (Regular.strip s l).1
    simp only [Regular.turn,Prod.dist_eq,max_le_iff,Real.dist_eq,Prod.fst_zero,
      Prod.snd_zero,sub_zero,abs_le]
    repeat' first | apply And.intro | linarith only [a,b,c,d]

theorem normal {r : ℝ} (big : 40000 ≤ r) (p : Pt) (b : Regular.Mask) :
    Box (Trace.center p) (7/8)
      ((fun z => z-Regular.offset p) '' Regular.outline (1/(10*r)) b) := by
  rw [Regular.contour]
  rintro _ ⟨_,⟨y,k,rfl⟩,rfl⟩
  change dist (Regular.move y - Regular.offset p) _ ≤ _
  rw [show Regular.move y-Regular.offset p = y + Trace.center p by
    unfold Regular.move Regular.offset; abel,dist_add_self_left]
  simpa [dist_zero_right] using bounds (Regular.small big) b y k

theorem axis_bound (e : step p q) (flip far : Bool) {r : ℝ} {x y : ℝ}
    (hx : |x| ≤ r) (hy : |y| ≤ r) :
    dist (Lock.place (Fabric.view e flip far).u (Fabric.view e flip far).v (x,y)) 0 ≤ r := by
  have a := Trunk.near_iff.mpr e
  simp only [Trunk.neighbors,List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl|rfl|rfl <;> cases flip <;> cases far <;>
    simp [Fabric.view,Fabric.hand,Fabric.across,Fabric.shaft,Trunk.transverse,
      realPt,Lock.place,max_le_iff,hx,hy]

theorem vertices {r : ℝ} (big : 40000 ≤ r) (i : Fin 10) :
    |(Ten.Fork.tile r i).1/10| ≤ 7/8 ∧ |(Ten.Fork.tile r i).2/10-7/8| ≤ 7/8 := by
  have a := Ten.Fork.scaled (show 10000 ≤ r by linarith)
  simp only [one_div] at a
  fin_cases i <;> norm_num [Ten.Fork.tile,Ten.Fork.vertex,abs_le] <;>
    repeat' first | apply And.intro | linarith only [a.pos,a.hi,a.ul,a.uh,a.vl,a.vh,a.zl,a.zh]

theorem tine {r : ℝ} (big : 40000 ≤ r) (e : step p q) (flip far : Bool) :
    let T := Fabric.view e flip far
    Box (Trace.center p) (7/8)
      ((fun z => z-Fabric.Tines.shift T p) '' Lock.Plate.corners (Fabric.Tines.outline T r)) := by
  intro T
  rw [Fabric.Tines.corners]
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  change dist (Fabric.Tines.point T r i - Fabric.Tines.shift T p) _ ≤ _
  rw [show Fabric.Tines.point T r i - Fabric.Tines.shift T p =
      Lock.place T.u T.v ((Ten.Fork.tile r i).1/10,(Ten.Fork.tile r i).2/10-7/8) +
      Trace.center p by
    ext <;> simp [Fabric.Tines.point,Fabric.Tines.shift,Fabric.Tines.level,embed,Lock.place] <;> ring,
    dist_add_self_left]
  simpa [dist_zero_right] using axis_bound e flip far (vertices big i).1 (vertices big i).2

structure Ready (sense : Sheet u h Q → Bool) (L : ℚ) (v : Distance.Block Q)
    (S : Tile (Regular.cell h v)) : Prop where
  seats : Regular.fitsAt sense L (Regular.cell h v) S
  roof : RoofAt sense L (Regular.cell h v) S
  size : Box (Trace.center (Block.cell v)) (7/8) (corners S)

theorem frame (big : 40000 ≤ L) {sense : Sheet u h Q → Bool} (ok : Regular.Agrees sense)
    (v : Distance.Block Q) : ∃ S, Ready sense L v S := by
  have g : (40000:ℝ) ≤ L := by exact_mod_cast big
  by_cases t : Bough.Mark v
  · exact ⟨_,Regular.fork_ready big ok t,fork big ok t,tine g (Bough.leg h v) false false⟩
  exact ⟨_,Regular.mounted big sense (Regular.narrow h t),
    regular big sense (Regular.narrow h t),normal g _ _⟩

theorem supply (big : 40000 ≤ L) (preset : Sheet u h Q → Bool) :
    ∃ S : ∀ v : Distance.Block Q, Tile (Regular.cell h v),
      ∀ v, Ready (Bough.sense preset) L v (S v) :=
  Classical.axiomOfChoice (frame big
    (show Regular.Agrees (Bough.sense preset) from
      fun w k e f j => Bough.compatible preset w e f k j))

end VertexDecision.Universal.Awning

