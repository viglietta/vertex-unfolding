import VertexDecision.UniversalProngPrint

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.Prong.Time
open Flare Trace Trace.Build Tilt Fabric Distance
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Regular (simple Arrives socket other reaches cell edge)
open Wire (Sheet route)
open Printer
open TileTime (Tool lookup lookup_cell lookup_station cellT maskT Senses via carriedVia
  blockName plate plateT centerT pinT Stations work namedT mainT)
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
    (ok : ∀ j : Lattice.Parts Q, k = .inr j → r.map real2 = (TileTime.face big s k e).rim) :
    (shape a L k r).map real2 = (face big s k e).rim := by
  have t (z : Distance.Block Q) (b : Decor.active (cell h z) = false) :
      (shape a L (cell h z) r).map real2 = (face big s _ b).rim := by
    rw [shape,lookup_cell,face_eq]
    exact plate_eq a big z
  rcases k with ((g|l)|⟨y,_|_⟩|w)|j
  · exact t (.inl g) e
  · contradiction
  · contradiction
  · exact t (.inr y) e
  · contradiction
  rw [shape,lookup_station]
  exact ok j rfl

theorem port_eq (k : Sheet u h Q) (e : Decor.active k = false) (x : XY) (r : P2)
    (ok : ∀ j : Lattice.Parts Q, k = .inr j → real2 r = atCorner (TileTime.face big s k e).origin (Lattice.unit u)⁻¹ x) :
    real2 (port a k x r) = atCorner (face big s k e).origin (Lattice.unit u)⁻¹ x := by
  have t (z : Distance.Block Q) (b : Decor.active (cell h z) = false) :
      real2 (port a (cell h z) x r) = atCorner (face big s _ b).origin (Lattice.unit u)⁻¹ x := by
    rw [port,lookup_cell,face_eq]
    exact post_eq a big z x
  rcases k with ((g|l)|⟨y,_|_⟩|w)|j
  · exact t (.inl g) e
  · contradiction
  · contradiction
  · exact t (.inr y) e
  · contradiction
  rw [port,lookup_station]
  exact ok j rfl

variable (p : PrintOrder (route u h Q).board) (f : Decor.Weld p.data.D → Bool)

def update (L : ℚ) (a : Sheet u h Q → Bool) (r : BaseData (work p f)) : BaseData (work p f) where
  rim i := shape a L (p.rank.symm i) (r.rim i)
  main k b := port a (p.rank.symm (Stamp.oldFace (work p f) k b))
    (Stamp.oldPoint (work p f) k b) (r.main k b)
  side := r.side

def Complete (r : BaseData (work p f)) : Prop :=
  (∀ i (e : Decor.rankedRole p Decor.active i = false),
    (r.rim i).map real2 = (face big s (p.rank.symm i) e).rim) ∧
  ∀ k b (e : Decor.rankedRole p Decor.active (Stamp.oldFace (work p f) k b) = false),
    real2 (r.main k b) = atCorner (face big s (p.rank.symm (Stamp.oldFace (work p f) k b)) e).origin
      (Lattice.unit u)⁻¹ (Stamp.oldPoint (work p f) k b)

theorem complete (r : BaseData (work p f)) (ok : TileTime.StationMatch big s p f r) :
    Complete big s p f (update p f L a r) :=
  ⟨fun i e => shape_eq big s _ e (r.rim i) (ok.1 i e),
    fun k b e => port_eq big s _ e _ (r.main k b) (ok.2 k b e)⟩

end

variable {a : ∀ i, Sheet (u i) (h i) (Q i) → Bool} {L : A → ℚ}
  {p : ∀ i, PrintOrder (route (u i) (h i) (Q i)).board}
  {f : ∀ i, Decor.Weld (p i).data.D → Bool} {r : ∀ i, BaseData (work (p i) (f i))}

theorem updateT (d : TileTime.Ready w h Q) (s : Senses w a) (hu : Zval w u) (l : Qval w L)
    (o : Fast w fun i => (p i).output) (names : ∀ i, (p i).name = Printer.name)
    (t : Fast w fun i => (work (p i) (f i)).input) (b : Fast w fun i => (r i).input) :
    Fast w fun i => (update (p i) (f i) (L i) (a i) (r i)).input := by
  apply Decor.Time.baseT t (s:=fun i => update (p i) (f i) (L i) (a i) (r i))
  · intro B v j k vj vk
    exact shapeT (a:=fun i => a (j i)) (via d j vj) (carriedVia s j vj) (l.via j vj)
      (namedT (p:=fun i => p (j i)) (o.via j vj) (fun i => names (j i)) vk)
      (Decor.Time.pickT (Rows.via (Decor.Time.rimsT b) j vj) vk)
  · intro B v j k vj vk z
    obtain ⟨x,m⟩ := Stamp.endpointT (q:=fun i => work (p (j i)) (f (j i))) (t.via j vj) vk z
    exact portT (a:=fun i => a (j i)) (via d j vj) (carriedVia s j vj) (hu.via j vj)
      (namedT (p:=fun i => p (j i)) (o.via j vj) (fun i => names (j i)) x) m
      (mainT (r:=fun i => r (j i)) (b.via j vj) vk z)
  intro B v j k vj vk z
  exact Decor.Time.sideT (s:=fun i => r (j i)) (b.via j vj) vk (j:=fun _ => z) (Fast.const [z])


end VertexDecision.Universal.Prong.Time

