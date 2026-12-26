import VertexDecision.UniversalWideProfiles
import VertexDecision.UniversalDistrict

noncomputable section
namespace VertexDecision.Universal.Canopy
open Flare Trace Trace.Build Tilt
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Wire (Sheet Frame route)
open VertexDecision.Universal.Lattice (unit read rate)
open Distance (Block Rail Box FramePin Bounded Routed)
open Ten.World (Pose)
open Branches Ten.Opening
open Awning (carry layer Short Far chart)
open scoped Classical
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {v w : Distance.Block Q} {e f : Rail u h Q} {x y : XY}
    {i k : Sheet u h Q} {sense : Sheet u h Q → Bool} {S : TileTime.Stations L sense}
    {big : 40000 ≤ L} {large : 10^9 ≤ u} {s δ ε : ℝ} {D : Design Q s}
    {p q : Frame u h Q} {M : Sheet u h Q → Motion} {A B : Set V2}
    {b j b' j' : Bool} {d l l' : ℕ} {a : ℕ → Turn}

def marks (big : 40000 ≤ L) (S : TileTime.Stations L sense) (i : Sheet u h Q) : Set V2 :=
  let T := Fabric.Wide.part big S i
  (fun z => z - T.origin) '' Lock.Plate.corners T.rim

def position (D : Design Q s) (big : 40000 ≤ L) (S : TileTime.Stations L sense)
    (p : Frame u h Q) : Pose :=
  PhysicalHinge.shift (D.pos (Distance.owner p) - (Fabric.Wide.part big S (.inl p)).origin)

def face (D : Design Q s) (big : 40000 ≤ L) (S : TileTime.Stations L sense)
    (p : Frame u h Q) := carry D p '' marks big S (.inl p)

theorem direct (D : Design Q s) (big : 40000 ≤ L) (S : TileTime.Stations L sense)
    (p : Frame u h Q) : PhysicalHinge.Direct (position D big S p) :=
  PhysicalHinge.shift_direct _

theorem placed (D : Design Q s) (big : 40000 ≤ L) (S : TileTime.Stations L sense)
    (p : Frame u h Q) :
    (position D big S p).view '' Lock.Plate.corners (Fabric.Wide.part big S (.inl p)).rim = face D big S p := by
  simp only [face,marks,Set.image_image]
  apply Set.image_congr
  intro z _
  rw [position,PhysicalHinge.shift_view,Awning.carry]
  abel

theorem pin_at (D : Design Q s) (big : 40000 ≤ L) (S : TileTime.Stations L sense)
    (p : Frame u h Q) (x : XY) :
    (position D big S p).view (Fabric.Wide.origin big S (.inl p) x) =
      D.pos (Distance.owner p) + read u x := by
  rw [position,PhysicalHinge.shift_view,Fabric.Wide.origin,atCorner,Lattice.read]
  abel

theorem tile (big : 40000 ≤ L) (S : TileTime.Stations L sense) (v : Distance.Block Q) :
    marks big S (Regular.cell h v) = (fun z => z - Regular.offset (Block.cell v)) ''
      Lock.Plate.corners (Prong.slimList L sense v) := by
  have q : ¬Decor.active (Regular.cell h v) = true := Bool.eq_false_iff.mp (Regular.passive h v)
  simp only [marks,Fabric.Wide.part,Fabric.Wide.sheet,dite_eq_right q,Fabric.Wide.panel,Prong.face_eq]
  rfl

theorem link (big : 40000 ≤ L) (S : TileTime.Stations L sense) (e : Rail u h Q) :
    marks big S (Regular.edge e) = Awning.main sense L e := by
  have g := Fabric.Wide.live (Fabric.connectors h Q) h big sense (Fabric.Wide.panel big S)
    (Regular.edge e) (Regular.active e)
  simp only [marks,Fabric.Wide.part,g.1,g.2]
  rfl

theorem size (big : 40000 ≤ L) (S : TileTime.Stations L sense) (v : Distance.Block Q) :
    Box (Trace.center (Block.cell v)) (7/8) (marks big S (Regular.cell h v)) := by
  rw [tile]
  exact (Prong.flexible big sense v).size

theorem roof (big : 40000 ≤ L) (S : TileTime.Stations L sense)
    (g : Regular.paired (Regular.cell h v) k x) (t : Decor.active k = true) :
    Roof L (chart sense L k t x ⁻¹' marks big S (Regular.cell h v)) := by
  have w := (Prong.flexible big sense v).passes k x g t
  rw [tile]
  have e : chart sense L k t x ⁻¹'
      ((fun z => z - Regular.offset (Block.cell v)) '' Lock.Plate.corners (Prong.slimList L sense v)) =
      Prong.profile L sense v k t x ⁻¹' Lock.Plate.corners (Prong.slimList L sense v) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_image]
    have eq : chart sense L k t x z + Regular.offset (Block.cell v) = Prong.profile L sense v k t x z := by
      simp only [Awning.chart,Prong.profile,Prong.mark,embed,atCorner,Lattice.read]
      abel
    simp only [sub_eq_iff_eq_add,eq,exists_eq_right]
  exact e.symm ▸ w.2.1

end VertexDecision.Universal.Canopy
