import VertexDecision.UniversalAwningGap
import VertexDecision.UniversalBeamPanel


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


open Branches Ten.Opening
variable {d l : ℕ} {r δ : ℝ} {a : ℕ → Turn} {b j : Bool}
    {sense : Sheet u h Q → Bool} {z : V2}

open Distance (owner owner_used Bounded)
variable {s : ℝ} {D : Design Q s} {S : Tile (Regular.cell h v)}
    {T : Tile (Regular.cell h w)} {far : Bool} {l' : ℕ} {b' j' : Bool}
    {a' : ℕ → Turn} {δ' : ℝ}

theorem canonical (big : 40000 ≤ L) (ok : TileTime.Compatible sense) (v : Distance.Block Q) :
    Ready sense L v (TileTime.tile sense big v) := by
  have g : (40000:ℝ) ≤ L := by exact_mod_cast big
  refine ⟨TileTime.frame big ok v,?_,?_⟩
  · rw [TileTime.tile]
    split
    · exact regular big sense ‹_›
    rename_i t
    intro k x inc a
    obtain ⟨e,f,eq,rfl,rfl⟩ := Regular.pair inc
    obtain ⟨j,p,z⟩ := ok v e f t eq
    let T := Bough.pose h v
    change Roof L (embed (((Fabric.connectors h Q).part (Regular.edge e) (Regular.active e)).axes
      (sense (Regular.edge e)) (Rail.tip e f))
        (atCorner (Fabric.Tines.shift T (Block.cell v)) (unit u)⁻¹ (Rail.tip e f)) (Fabric.factor L) ⁻¹'
          Lock.Plate.corners (Fabric.Tines.outline T L))
    rw [Regular.axes,z,Regular.lines _ _ _ eq,Fabric.Tines.post T (L:ℝ) h p,Fabric.Tines.corners]
    exact Fabric.Tines.roof T g j
  rw [TileTime.tile]
  split
  · exact normal g _ _
  exact tine g (Bough.leg h v) false false

theorem physical (large : 10^9 ≤ u) (big : 40000 ≤ L) (v : Distance.Block Q) :
    let P := Beam.panel h Q large big
    Ready P.sense L v (P.rest (Regular.cell h v) (Regular.passive h v)) := by
  intro P
  have e : P.rest (Regular.cell h v) (Regular.passive h v) = TileTime.tile P.sense big v := by
    cases v <;> rfl
  rw [e]
  exact canonical big (TileTime.compatible _) v

theorem wire_end (large : 10^9 ≤ u) (big : 40000 ≤ L) (small : Bounded D (1/100))
    (ok : Allowed d L a δ) (len : Short d L) (v : Distance.Block Q)
    (e : Rail u h Q) (b j : Bool) (g : l ≤ d+3) :
    let P := Beam.panel h Q large big
    let T := P.rest (Regular.cell h v) (Regular.passive h v)
    (convexHull ℝ (layer D P.sense L e d a b j l) ∩ convexHull ℝ (stage D T)).Nonempty ↔
      l = d+3 ∧ (route u h Q).board.adj (Regular.cell h v) (Regular.edge e) :=
  contact_iff small ok len (physical large big v) g

theorem device_end (large : 10^9 ≤ u) (big : 40000 ≤ L) {r : Lattice.Parts Q}
    (a : Device.supported r.1) :
    let P := Beam.panel h Q large big
    RoofAt P.sense L (.inr r) (P.rest (.inr r) (Device.passive a h r.2)) := by
  intro P
  have e : P.rest (.inr r) (Device.passive a h r.2) = Device.install h large big r a := by
    change (Beam.partAt (h:=h) large big r _).val = _
    unfold Beam.partAt
    split
    · rfl
    contradiction
  rw [e]
  exact Device.fixed large big r a (fun _ => rfl)

end VertexDecision.Universal.Awning

