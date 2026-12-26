import VertexDecision.UniversalImprintOpen
import VertexDecision.UniversalWideInteger

noncomputable section
namespace VertexDecision.Universal.Printing
open Flare Trace Trace.Build Tilt Branches UniversalWrite
open VertexDecision.Array (Equation)
open Wire (Sheet route)
open VertexDecision.Universal.Lattice (rate)
open Decor (Sound Weld main anchor)
open Printer (PrintOrder)
open Fabric.Wide (part origin base seat)
open Ten.World (Pose)
open scoped Classical
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {sense : Sheet u h Q → Bool} {big : 40000 ≤ L}
    {S : TileTime.Stations L sense} {d : ℕ} {α : ℕ → Turn}
    {D : Design Q (rate u)} {G : Sheet u h Q → V2 → V2}
    {p : PrintOrder (route u h Q).board}
    {a : Sound p.data.D} {t : p.data.D.graph.Tree}
    {c : Exclusive.Clear p.data.D.pins} {f : Weld p.data.D → Bool}
    {mode : ∀ w, Decor.rankedRole p Decor.active (main f w false) = true ∧
      Decor.rankedRole p Decor.active (main f w true) = false}

def face (big : 40000 ≤ L) (S : TileTime.Stations L sense) (G : Sheet u h Q → V2 → V2)
    (i : Sheet u h Q) :=
  G i '' Lock.Plate.corners (Fabric.Wide.part big S i).rim

def pinAt (big : 40000 ≤ L) (S : TileTime.Stations L sense) (G : Sheet u h Q → V2 → V2)
    (i : Sheet u h Q) (x : XY) := G i (origin big S i x)

structure Main (big : 40000 ≤ L) (S : TileTime.Stations L sense) (D : Design Q (rate u))
    (G : Sheet u h Q → V2 → V2) : Prop where
  rigid : Imprint.Rigid G
  direct : Imprint.Direct G
  plug : Drive.Plugs D (pinAt big S G)
  pin : ∀ q ∈ (route u h Q).board.pins,
    pinAt big S G q.src q.left = pinAt big S G q.dst q.right
  joined : ∀ q ∈ (route u h Q).board.pins, convexHull ℝ (face big S G q.src) ∩
    convexHull ℝ (face big S G q.dst) = {pinAt big S G q.src q.left}
  clear : ∀ i j, i ≠ j → ¬(route u h Q).board.adj i j →
    Imprint.clears (face big S G i) (face big S G j) (Drive.phaseAt h D i) (Drive.phaseAt h D j)

theorem render (G : Sheet u h Q → V2 → V2)
    (i : Fin p.data.n) :
    Imprint.core (base big S p a t c mode) (G ∘ p.rank.symm) i = face big S G (p.rank.symm i) := by
  change G (p.rank.symm i) '' Lock.Plate.corners (Fabric.Wide.numbered big S p i).rim = _
  rw [(Fabric.Wide.match_part big S p i).1]
  rfl

theorem corner (i : Fin p.data.n) (x : XY) :
    (base big S p a t c mode).old i x = origin big S (p.rank.symm i) x := by
  change atCorner (Fabric.Wide.numbered big S p i).origin _ x = _
  rw [(Fabric.Wide.match_part big S p i).2]
  rfl

theorem inverse (p : PrintOrder (route u h Q).board) (q : Pin (Fin p.data.n))
    (e : q ∈ p.data.D.pins) : q.map p.rank.symm ∈ (route u h Q).board.pins := by
  obtain ⟨⟨i,j,x,y⟩,k,rfl⟩ := List.mem_map.mp e
  simpa only [Pin.map,Equiv.symm_apply_apply] using p.pin_eq.mem_iff.mp k

theorem link (p : PrintOrder (route u h Q).board) (i j : Fin p.data.n)
    (e : (route u h Q).board.adj (p.rank.symm i) (p.rank.symm j)) : p.data.D.adj i j := by
  obtain ⟨q,w,b⟩ := e
  refine ⟨q.map p.rank,List.mem_map_of_mem (p.pin_eq.mem_iff.mpr w),?_⟩
  rcases b with b|b
  · exact .inl ⟨p.rank.eq_symm_apply.mp b.1,p.rank.eq_symm_apply.mp b.2⟩
  exact .inr ⟨p.rank.eq_symm_apply.mp b.1,p.rank.eq_symm_apply.mp b.2⟩

end VertexDecision.Universal.Printing
