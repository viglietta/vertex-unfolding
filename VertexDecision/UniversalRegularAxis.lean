import VertexDecision.UniversalRegularInstall

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000

open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Distance (Block Rail)
open VertexDecision.Universal.Wire (Sheet Frame route)
variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v : Distance.Block Q} {e : Rail u h Q} {x : XY}
set_option synthInstance.maxSize 16384

open Ten.World

theorem near_end {p q : Pt} (s : step p q) (hu : 0 < u) :
    Trunk.post u p q ≠ Trunk.post u q p := by
  intro k
  have t := (Trunk.post_inj hu s (Trunk.back s) k).1
  subst q
  simp [step] at s

theorem forward_edge (e : Rail u h Q) (far : Bool) :
    ((Fabric.connectors h Q).part (edge e) (active e)).far (Rail.tip e far) = far := by
  apply Eq.trans (b := (Fabric.grid u (Rail.adj e)).far (Rail.tip e far))
  · rcases e with k|z|l <;> rfl
  cases far
  · simp [Fabric.Packet.far,Fabric.grid,Fabric.control,Rail.tip,near_end (Rail.adj e) h]
  simp [Fabric.Packet.far,Fabric.grid,Fabric.control,Rail.tip]

theorem byEnds {a b c d : Pt} (s : step a b) (t : step c d) (flip far : Bool)
    (l : a = c) (r : b = d) : Fabric.view s flip far = Fabric.view t flip far := by
  subst c d
  rfl

theorem axes (e : Rail u h Q) (far flip : Bool) :
    ((Fabric.connectors h Q).part (edge e) (active e)).axes flip (Rail.tip e far) =
      Fabric.view (Rail.adj e) flip far := by
  rw [Fabric.Packet.axes,forward_edge]
  apply byEnds <;> rcases e with k|⟨z,i⟩|⟨v,l⟩ <;>
    simp only [edge,Fabric.connectors,Fabric.packet,Fabric.frame,Rail.face,Rail.start,
      Rail.stop,Outlet.start,Outlet.stop,Wire.link,Wire.tail,Sum.elim_inl,Sum.elim_inr,Fabric.grid,Trunk.place]

theorem swing {p q : Pt} (e : step p q) (far flip : Bool) (i : Fin 4)
    (k : Fabric.hand far (Fabric.shaft p q) = axis i) :
    Fabric.view e flip far = pose i (flip ^^ far) := by
  have r : Fabric.across p q = turn (Fabric.shaft p q) := by
    ext <;> simp [Fabric.across,Fabric.shaft,turn,Trunk.transverse,realPt]
  have z : turn (axis i) = spin i (1,0) := by
    fin_cases i <;> simp [turn,axis,spin]
  have a : Fabric.shaft p q = Fabric.hand far (axis i) := by
    rw [← k]
    cases far <;> simp [Fabric.hand]
  have u : (Fabric.view e flip far).u = (pose i (flip ^^ far)).u := by
    change Fabric.hand flip (Fabric.across p q) = Fabric.hand (flip ^^ far) (spin i (1,0))
    rw [r,a,← z]
    cases flip <;> cases far <;> ext <;> simp [Fabric.hand,turn]
  have v : (Fabric.view e flip far).v = (pose i (flip ^^ far)).v := by
    change Fabric.hand (!far) (Fabric.shaft p q) = -axis i
    rw [a]
    cases far <;> simp [Fabric.hand]
  have equal {A B : Pose} (e : A.org = B.org) (a : A.u = B.u) (b : A.v = B.v) : A = B := by
    cases A; cases B; congr
  exact equal rfl u v

theorem setting (e : Rail u h Q) (far flip : Bool) {i : Fin 4}
    (k : realPt (other e far - socket e far) = axis i) :
    ((Fabric.connectors h Q).part (edge e) (active e)).axes flip (Rail.tip e far) =
      pose i (flip ^^ far) := by
  rw [axes]
  apply swing
  rw [← k]
  cases far <;> ext <;> simp [Fabric.hand,Fabric.shaft,socket,other,realPt]

end VertexDecision.Universal.Regular
