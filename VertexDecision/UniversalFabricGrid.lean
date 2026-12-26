import VertexDecision.UniversalFabricRings
import VertexDecision.UniversalFabricSeat

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

namespace Tines
open Tilt
open VertexMachine.UniversalRun (receiver)

variable {p q : Pt} {L : ℝ} {T : Pose} {x : XY} {u : ℤ}

def ray (T : Pose) : Option Bool → V2
  | none => -T.v
  | some b => hand b T.u

def level (T : Pose) := (7/8:ℝ) • T.v
def shift (T : Pose) (p : Pt) := level T - Trace.center p
def Faces (T : Pose) (p : Pt) (use : Pt → Prop) :=
  ∀ v, step p v → use v → ∃ j, realPt (v-p) = ray T j

theorem chosen (T : Pose) (L : ℝ) (port : Option Bool) :
    point T L (pin port) = level T + (7/8:ℝ) • ray T port := by
  rcases port with _|(_|_) <;> ext <;>
    simp [ray,level,pin,point,embed,Fork.tile,Fork.vertex,Lock.place,hand] <;> ring

theorem held (T : Pose) {L : ℚ} (big : (40000:ℚ) ≤ L) (port : Option Bool) :
    ∀ z ∈ Stock.shown L 0 (.inl true),
      embed (transform T port) (point T L (pin port)) (factor L) z ∈ base T L := by
  have a := accepts (by exact_mod_cast big : (40000:ℝ) ≤ L) T port
  rintro _ ⟨v,hv,rfl⟩
  change v ∈ receiver L at hv
  simp only [receiver,List.mem_cons,List.not_mem_nil,or_false] at hv
  change real2 v ∈ (embed (transform T port) (point T L (pin port)) (factor L)) ⁻¹' base T L
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · simpa [real2] using a.left
  · simpa [real2] using a.knee
  · simpa [real2,show ((0,0):V2) = 0 from rfl] using a.zero
  · simpa [real2] using a.right
  simpa [real2] using a.high

theorem bound (e : step p q) (flip : Bool) {z : V2} (x : |z.1| ≤ 1/5) (y : |z.2| ≤ 1/5) :
    |((view e flip false).dual z).1| ≤ 1/5 ∧ |((view e flip false).dual z).2| ≤ 1/5 := by
  simp only [one_div] at x y
  have a := Trunk.near_iff.mpr e
  simp only [Trunk.neighbors,List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl|rfl|rfl <;> cases flip <;>
    simp [view,Pose.dual,hand,shaft,across,realPt,Trunk.transverse,dot2,x,y]

theorem square (big : 40000 ≤ L) (e : step p q) (flip : Bool) {z : V2}
    (x : |z.1| ≤ 1/5) (y : |z.2| ≤ 1/5) :
    level (view e flip false) + z ∈ base (view e flip false) L := by
  let t := view e flip false
  obtain ⟨a,b⟩ := bound e flip x y
  have i : |10*(t.dual z).1| ≤ 2 := by rw [abs_mul]; norm_num; linarith
  have j : |10*(t.dual z).2| ≤ 2 := by rw [abs_mul]; norm_num; linarith
  have f : level t + z = embed t 0 (1/10) (10*(t.dual z).1,35/4+10*(t.dual z).2) := by
    have d : z = Lock.place t.u t.v (t.dual z) := (t.dual_place z).symm
    conv_lhs => rw [d]
    ext <;> simp [level,embed,Lock.place] <;> ring
  rw [show view e flip false = t from rfl,f]
  exact central big t i j

theorem center_in (big : 40000 ≤ L) (e : step p q) (flip : Bool) (hu : 0 < u)
    (hx : x ∈ Trunk.core u p) :
    atCorner (shift (view e flip false) p) (unit u)⁻¹ x ∈ base (view e flip false) L := by
  let T := view e flip false
  have a : Lattice.LR u (Lattice.fortieths u 8) (1/5) := by
    convert Lattice.fortieths_ok u 8 using 1
    norm_num
  have v := (Lattice.LR.zero u).xy a
  have w := a.xy (Lattice.LR.zero u)
  have g := Trunk.middle_ok u p
  have r {y : V2} {t : XY} (ok : Lattice.At u t y)
      (s : |(y-Trace.center p).1| ≤ 1/5) (k : |(y-Trace.center p).2| ≤ 1/5) :
      atCorner (shift T p) (unit u)⁻¹ t ∈ base T L := by
    change level T - Trace.center p + Lattice.read u t ∈ _
    rw [ok.read_eq hu,sub_add_eq_add_sub,add_sub_assoc]
    exact square big e flip s k
  simp only [Trunk.core,Trunk.frame,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · apply r ((g.sub w).sub v) <;> norm_num
  · apply r ((g.add w).sub v) <;> norm_num
  · apply r ((g.add w).add v) <;> norm_num
  apply r ((g.sub w).add v) <;> norm_num

end Tines
end VertexDecision.Universal.Fabric

