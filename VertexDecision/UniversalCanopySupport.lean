import VertexDecision.UniversalCanopyFrame
import VertexDecision.UniversalPrintingRows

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


open VertexDecision.Universal.Lattice (endpiece Address LeadsOf StationPart)
open TileTime (stations preset)
variable {E : Design Q (rate u)} {z : Lattice.Parts Q} {t : LeadsOf u h Q}

open Printing (Hook pinAt)
variable {W : Sheet u h Q → V2 → V2}

def Framed (D : Design Q s) (big : 40000 ≤ L) (S : TileTime.Stations L sense)
    (W : Sheet u h Q → V2 → V2) := ∀ p, W (.inl p) = (position D big S p).view

theorem hooked (g : Hook (.inl p) x) : Key p x := by
  obtain ⟨i,_,r|r⟩ := g.pair
  · exact Exclusive.slot_iff.mpr ⟨_,r,.inr rfl⟩
  exact Exclusive.slot_iff.mpr ⟨_,r,.inl rfl⟩

theorem Framed.at_pin (m : Framed D big S W) (p : Frame u h Q) (x : XY) :
    pinAt big S W (.inl p) x = hit D big S p x := by
  rw [pinAt,m _]; rfl

theorem Framed.placed (m : Framed D big S W) (p : Frame u h Q) :
    Printing.face big S W (.inl p) = core D big S p := by
  rw [Printing.face,m _]; rfl

theorem Framed.covers (m : Framed D big S W) (g : Decor.active (.inl p) = true) :
    Printing.row big S W d a (.inl p) g x j l = extra D big S p g x d a j l := by
  rw [Printing.row,m _]; rfl

theorem Framed.rigid (m : Framed D big S W) (p : Frame u h Q) (x y : V2) :
    sq2 (W (.inl p) x - W (.inl p) y) = sq2 (x-y) := by
  rw [m _]; exact Canopy.rigid D big S p x y

theorem Framed.direct (m : Framed D big S W) (p : Frame u h Q) (x y z : V2) :
    Cell.turn (W (.inl p) x) (W (.inl p) y) (W (.inl p) z) = Cell.turn x y z := by
  rw [m _]; exact orientation D big S p x y z

theorem Framed.plug (m : Framed D big S W) (p : Frame u h Q) (x : XY) :
    pinAt big S W (.inl p) x = D.pos (Distance.owner p) + read u x := by
  rw [m.at_pin,hit_eq]

theorem Framed.joint (m : Framed D big S W) (small : Bounded D (1/100))
    (q : Pin (Frame u h Q)) (k : q ∈ (Wire.frame u h Q).pins) :
    pinAt big S W (.inl q.src) q.left = pinAt big S W (.inl q.dst) q.right ∧
    convexHull ℝ (Printing.face big S W (.inl q.src)) ∩ convexHull ℝ (Printing.face big S W (.inl q.dst)) =
      {pinAt big S W (.inl q.src) q.left} := by
  rw [m.at_pin,m.at_pin,m.placed,m.placed]
  exact frame_joint small q k

theorem Framed.clear (m : Framed D big S W) (small : Bounded D (1/100))
    (ne : (Sum.inl p : Sheet u h Q) ≠ .inl q)
    (diff : ¬(route u h Q).board.adj (.inl p) (.inl q)) (σ τ : UniversalWrite.Stage) :
    Imprint.clears (Printing.face big S W (.inl p)) (Printing.face big S W (.inl q)) σ τ := by
  rw [m.placed,m.placed]
  exact stable small (fun r => ne (congrArg _ r)) diff σ τ

theorem Framed.spine (m : Framed D big S W) (g : Hook (.inl p) x) :
    Printing.row big S W d a (.inl p) g.live x j (d+3) = Printing.face big S W (.inl p) := by
  rw [m.covers,m.placed]
  exact fixed (hooked g)

theorem Framed.far (m : Framed D big S W) (small : Bounded D (1/100))
    (ok : Allowed d L a δ) (len : Awning.Short d L) (g : Hook (.inl p) x) (k : l ≤ d+2)
    (ne : (Sum.inl p : Sheet u h Q) ≠ .inl q) :
    Disjoint (convexHull ℝ (Printing.row big S W d a (.inl p) g.live x j l))
      (convexHull ℝ (Printing.face big S W (.inl q))) := by
  rw [m.covers,m.placed]
  exact apart small ok len (hooked g) k (fun r => ne (congrArg _ r))

theorem Framed.pair (m : Framed D big S W) (small : Bounded D (1/100))
    (ok : Decorated d L a) (len : Awning.Short d L)
    (g : Hook (.inl p) x) (g' : Hook (.inl q) y)
    (ne : ((Sum.inl p : Sheet u h Q),x) ≠ (.inl q,y)) (k : l ≤ d+2) (k' : l' ≤ d+2) :
    Disjoint (convexHull ℝ (Printing.row big S W d a (.inl p) g.live x j l))
      (convexHull ℝ (Printing.row big S W d a (.inl q) g'.live y j' l')) := by
  rw [m.covers,m.covers]
  exact cross small ok len (hooked g) (hooked g') (fun r => ne (by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
    rfl)) k k'

theorem Framed.enters (m : Framed E big (stations h Q large big) W)
    (g : District.Window E h large big (endpiece t) A) :
    convexHull ℝ (Printing.face big (stations h Q large big) W (.inl (Wire.tail t))) ∩ convexHull ℝ A =
      {pinAt big (stations h Q large big) W (.inl (Wire.tail t)) ((route u h Q).site t)} := by
  rw [m.placed,m.at_pin]
  exact lead_joint g

theorem Framed.jack (m : Framed E big (stations h Q large big) W) (t : LeadsOf u h Q) :
    pinAt big (stations h Q large big) W (.inl (Wire.tail t)) ((route u h Q).site t) =
      E.pos (Lattice.owner t) + read u ((route u h Q).site t) := by
  rw [m.at_pin,lead]

theorem Framed.window (m : Framed E big (stations h Q large big) W)
    (tr : Routed E M) (ok : Allowed d L a δ) (len : Awning.Short d L)
    (g : Hook (.inl p) x) (k : l ≤ d+2) (w : District.Window E h large big z A) :
    Disjoint (convexHull ℝ (Printing.row big (stations h Q large big) W d a (.inl p) g.live x j l))
      (convexHull ℝ A) := by
  rw [m.covers]
  exact avoids w tr ok len (hooked g) k

theorem Framed.side (m : Framed E big (stations h Q large big) W)
    (tr : Routed E M) (ok : Allowed d L a δ) (len : Awning.Short d L)
    (w : District.Window E h large big z A) (e : Decor.active (.inr z : Sheet u h Q) = true) :
    Disjoint (convexHull ℝ (Printing.face big (stations h Q large big) W (.inl p)))
      (convexHull ℝ A) := by
  rw [m.placed]
  exact lead_side w tr ok len e

theorem Framed.elsewhere (m : Framed E big (stations h Q large big) W)
    (tr : Routed E M) (ok : Allowed d L a δ) (len : Awning.Short d L)
    (w : District.Window E h large big z A) (f : A.Finite)
    (diff : ¬(route u h Q).board.adj (.inl p) (.inr z)) (σ τ : UniversalWrite.Stage) :
    Imprint.clears (Printing.face big (stations h Q large big) W (.inl p)) A σ τ := by
  rw [m.placed]
  exact lead_stable w tr ok len diff f σ τ

end VertexDecision.Universal.Canopy
