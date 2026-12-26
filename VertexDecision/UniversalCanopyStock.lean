import VertexDecision.UniversalCanopyPairs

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


private theorem listed {q : ℕ} {f : Fin q → P2} {g : Fin q → V2} (r : ∀ i, real2 (f i) = g i) :
    Stock.cloud ((List.finRange q).map f) = Set.range g := by
  ext z
  simp [Stock.cloud,r]

theorem stock (L : ℚ) (j : Bool) (i : Fin (d+3)) :
    Lock.Plate.corners (Stock.rim L d (.inr (j,i))) = raw d L j i := by
  rw [Stock.coords,Stock.vertices,Stock.polygon,ite_eq_right (ne_of_lt i.isLt),
      live (Nat.le_of_lt_succ i.isLt),Ten.Opening.row]
  split_ifs
  · exact listed (Stock.shifted_real Ten.Shape.Vdata L j)
  · exact listed (Stock.shifted_real Ten.Shape.Udata L j)
  exact listed Stock.lead_real

def traceAt (D : Design Q s) (sense : Sheet u h Q → Bool) (L : ℚ) (e : Rail u h Q)
    (d : ℕ) (a : ℕ → Turn) (b j : Bool) (l : ℕ) (z : V2) :=
  carry D (Rail.face e) (Awning.view sense L e b (Ten.Opening.move d L j a l z))

theorem layer_eq (big : 40000 ≤ L) (i : Fin (d+3)) :
    traceAt D sense L e d a b j i '' Lock.Plate.corners (Stock.rim L d (.inr (j,i))) =
      layer D sense L e d a b j i := by
  rw [stock,Awning.layer,Awning.retarget big b]
  simp only [Bool.xor_self,Ten.Opening.copy,Ten.Opening.side,Bool.false_eq_true,ite_false,
    Ten.Opening.points,Set.image_image]
  rfl

theorem metric (x y : V2) :
    sq2 (traceAt D sense L e d a b j l x - traceAt D sense L e d a b j l y) =
      Fabric.factor L ^ 2 * sq2 (x-y) := by
  simp only [traceAt,Awning.rigid,Awning.view,Awning.chart,Fabric.scaled,move_rigid]

theorem pin (m : l ≤ d+2) :
    traceAt D sense L e d a b j l (real2 (Stock.attachment L j d l)) =
      traceAt D sense L e d a b j (l+1) 0 := by
  simp only [traceAt,Stock.pinned,Ten.Opening.move,Function.comp_apply,draw_pin m]

theorem side_root (D : Design Q s) (big : 40000 ≤ L) (S : TileTime.Stations L sense)
    (e : Rail u h Q) (d : ℕ) (a : ℕ → Turn) (b j : Bool) :
    (position D big S (Rail.face e)).view
      ((Fabric.connectors h Q).side sense L (Regular.edge e) (Rail.tip e b) j) =
      traceAt D sense L e d a b j (d+3) 0 := by
  have g := Fabric.Wide.live (Fabric.connectors h Q) h big sense (Fabric.Wide.panel big S)
    (Regular.edge e) (Regular.active e)
  have zero : Ten.Opening.move d L j a (d+3) 0 = real2 (Stock.sidePin L j) := by
    simp only [Ten.Opening.move,Function.comp_apply,draw,Nat.sub_self,push,id_eq]
    exact Stock.transform_zero L j
  rw [position,PhysicalHinge.shift_view,Fabric.Wide.part,
    show Sum.inl (Rail.face e) = Regular.edge e by rfl,g.2,Fabric.Links.side,
    dite_eq_left (show Decor.active (Regular.edge e) = true from Regular.active e),Fabric.Packet.row_eq _ _ h big (Awning.member e b),
    traceAt,zero,Awning.carry]
  simp only [Awning.view,Awning.chart,Fabric.Packet.old,embed,atCorner,Lattice.read]
  abel

theorem successor (ok : Decorated d L a) (m : l ≤ d+2) :
    convexHull ℝ (layer D sense L e d a b j l) ∩ convexHull ℝ (layer D sense L e d a b j (l+1)) =
      {traceAt D sense L e d a b j (l+1) 0} := by
  have t : ∀ z, Awning.view sense L e b z = Awning.view sense L e false (Ten.Opening.side L b z) := by
    intro z
    rw [Awning.sides,Awning.sides]
    cases b
    · rfl
    exact Fabric.mirror _ _ _ ok.big z
  rw [Awning.successor ok m,traceAt,t]
  rfl

end VertexDecision.Universal.Canopy
