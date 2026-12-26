import VertexDecision.UniversalTileTimeLookup

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.TileTime
open Flare Trace Trace.Build Tilt Fabric Distance
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Regular (simple Arrives socket other reaches cell edge)
open Wire (Sheet route)
open Printer
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

variable {A B : Type} {w : A → Word} {v : B → Word} {u : A → ℤ}
  {h : ∀ i, 0 < u i} {n m : A → ℕ} {Q : ∀ i, Fin (m i) → Equation (Fin (n i))}
  {z : ∀ i, Distance.Block (Q i)} {e : ∀ i, Rail (u i) (h i) (Q i)}

open Decor.Time (BaseData)

section
variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u} {L : ℚ}
  {a : Sheet u h Q → Bool} (big : 40000 ≤ L) (s : Stations L a)

theorem shape_eq (k : Sheet u h Q) (e : Decor.active k = false) (r : List P2)
    (ok : ∀ j : Lattice.Parts Q, k = .inr j → r.map real2 = (face big s k e).rim) :
    (shape (sense a) L k r).map real2 = (face big s k e).rim := by
  have t (z : Distance.Block Q) (b : Decor.active (cell h z) = false) :
      (shape (sense a) L (cell h z) r).map real2 = (face big s _ b).rim := by
    rw [shape,lookup_cell,face_eq]
    exact plate_eq (sense a) big z
  rcases k with ((g|l)|⟨y,_|_⟩|w)|j
  · exact t (.inl g) e
  · contradiction
  · contradiction
  · exact t (.inr y) e
  · contradiction
  rw [shape,lookup_station]
  exact ok j rfl

theorem port_eq (k : Sheet u h Q) (e : Decor.active k = false) (x : XY) (r : P2)
    (ok : ∀ j : Lattice.Parts Q, k = .inr j → real2 r = atCorner (face big s k e).origin (Lattice.unit u)⁻¹ x) :
    real2 (port (sense a) k x r) = atCorner (face big s k e).origin (Lattice.unit u)⁻¹ x := by
  have t (z : Distance.Block Q) (b : Decor.active (cell h z) = false) :
      real2 (port (sense a) (cell h z) x r) = atCorner (face big s _ b).origin (Lattice.unit u)⁻¹ x := by
    rw [port,lookup_cell,face_eq]
    exact post_eq (sense a) big z x
  rcases k with ((g|l)|⟨y,_|_⟩|w)|j
  · exact t (.inl g) e
  · contradiction
  · contradiction
  · exact t (.inr y) e
  · contradiction
  rw [port,lookup_station]
  exact ok j rfl

variable (p : PrintOrder (route u h Q).board) (f : Decor.Weld p.data.D → Bool)

def work (p : PrintOrder (route u h Q).board) (f : Decor.Weld p.data.D → Bool) : Decor.Time.Job :=
  ⟨p.data,p.data.height,f⟩

def update (L : ℚ) (a : Sheet u h Q → Bool) (r : BaseData (work p f)) : BaseData (work p f) where
  rim i := shape (sense a) L (p.rank.symm i) (r.rim i)
  main k b := port (sense a) (p.rank.symm (Stamp.oldFace (work p f) k b))
    (Stamp.oldPoint (work p f) k b) (r.main k b)
  side := r.side

def StationMatch (r : BaseData (work p f)) : Prop :=
  (∀ i (e : Decor.rankedRole p Decor.active i = false) (j : Lattice.Parts Q),
    p.rank.symm i = .inr j → (r.rim i).map real2 = ((panel big s).other p i e).rim) ∧
  ∀ k b (e : Decor.rankedRole p Decor.active (Stamp.oldFace (work p f) k b) = false) (j : Lattice.Parts Q),
    p.rank.symm (Stamp.oldFace (work p f) k b) = .inr j → real2 (r.main k b) =
      atCorner ((panel big s).other p (Stamp.oldFace (work p f) k b) e).origin
        (Lattice.unit u)⁻¹ (Stamp.oldPoint (work p f) k b)

theorem complete (r : BaseData (work p f)) (ok : StationMatch big s p f r) :
    Stamp.Complete (work p f) u (Decor.rankedRole p Decor.active) ((panel big s).other p)
      (update p f L a r) :=
  ⟨fun i e => shape_eq big s _ e (r.rim i) (ok.1 i e),
    fun k b e => port_eq big s _ e _ (r.main k b) (ok.2 k b e)⟩

end

end VertexDecision.Universal.TileTime
