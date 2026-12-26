import VertexDecision.UniversalGarageGrid

noncomputable section
namespace VertexDecision.Universal.Garage
open Flare Trace.Build UniversalWrite
open Trace (Slot focus)
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read unit rate LeadsOf endpiece)
open Brace (Job)
open Bar (Node)
open SocketBlock (Piece)
open Wire (Sheet route)
open Distance (Box Bounded near_iff)
open Ten.Opening (Allowed)
open Ten.World (Pose)
open Branches (Turn)
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {up b f k : Bool} {D : Design Q (rate u)} {j : Job Q} {L : ℚ}
    {large : 10^9 ≤ u} {big : 40000 ≤ L} {i r : Node} {x y c : V2}
    {A B : Set V2} {a : ℕ → Turn} {N w : ℕ} {δ : ℝ}

def center (D : Design Q (rate u)) (j : Job Q) (up : Bool) :=
  Drive.offset D j up + read u (j.hub u up)

theorem focus_eq (h : 0 < u) (j : Job Q) (up : Bool) :
    read u (j.hub u up) =
      Trace.focus j.slot j.num + (if up then ((0,50):V2) else (0,-50)) := by
  have p : Lattice.At u (Lattice.grid u (0,50)) ((0,50):V2) := by
    simpa [realPt] using Lattice.grid_ok u (0,50)
  have q : read u (j.pos u) = Trace.focus j.slot j.num - ((0,50):V2) :=
    ((Lattice.focus_ok u j.slot j.num).sub p).read_eq h
  cases up
  · rw [show j.hub u false = j.pos u from rfl,q]
    ext <;> simp [sub_eq_add_neg]
  have e : read u (j.hub u true) = read u (j.pos u) + ((0,100):V2) := by
    have v : (0:ℝ) < u := by exact_mod_cast h
    ext <;> simp [Job.hub,SocketBlock.center,Lattice.read,realPt,Lattice.unit_eq,Bar.scale] <;>
      field_simp <;> ring
  rw [e,q]
  ext <;> simp <;> ring

theorem hub_eq (h : 0 < u) (D : Design Q (rate u)) (j : Job Q) (up : Bool) :
    center D j up =
    Measure.startAt D j + (if up then Measure.liftAt D j else 0) := by
  rw [center,focus_eq h]
  cases up <;> ext <;>
    simp [Measure.startAt,Measure.liftAt,Supply.Bank.climb,Drive.offset] <;> ring

def axis (j : Job Q) (u : ℤ) (up : Bool) (i : Node) :=
  read u (j.hub u up) + (1/10000000:ℝ) • realPt (dock up i)

theorem short_axis (h : 0 < u) (j : Job Q) (up : Bool) (p : Decor.short i = true) :
    Awning.axle ((Fabric.connectors h Q).part (j.tile h up i) p) = axis j u up i := by
  change Awning.axle (Fabric.socket up i p u (j.hub u up)) = _
  have v : (0:ℝ) < u := by exact_mod_cast h
  ext <;> simp [Awning.axle,Fabric.socket,Fabric.enlarge,Fabric.originAt,Bar.point,
    Trunk.post,Trunk.middle,Lattice.grid,Lattice.along,Lattice.fortieths,Lattice.factor,
    Bar.scale,axis,dock,p,Lattice.read,Lattice.unit_eq,realPt] <;>
    field_simp <;> ring

theorem fork_axis (j : Job Q) (u : ℤ) (up f : Bool) :
    read u (j.hub u up) - (8:ℝ) • (Fabric.Tines.rack up f).v = axis j u up .fork := by
  rw [axis,sub_eq_add_neg]
  congr 1
  cases up <;> cases f <;> ext <;>
    norm_num [dock,Decor.short,Brace.loc,Brace.head,SocketBlock.post,Bar.upside,Bar.joint,Bar.parent,
      Lattice.along,Fabric.Tines.rack,Fabric.view,Fabric.course,Fabric.Tines.inlet,Fabric.shaft,
      Fabric.hand,realPt]

theorem center_extent (p : ¬front i)
    (g : Box (axis j u up i) ((size i:ℝ)/10000000) A)
    (m : x ∈ convexHull ℝ (Measure.addAt (Drive.offset D j up) A)) :
    Inside (frame up i) (center D j up) x := by
  have f := near_iff.mpr (g.hull _ (Measure.moved m))
  simp only [axis,Slide.Near,abs_le,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,realPt] at f
  simp only [frame,p,ite_false,Inside,center,Prod.fst_add,Prod.snd_add,Int.cast_add,Int.cast_sub]
  repeat' first | apply And.intro | linarith only [f]

end VertexDecision.Universal.Garage

