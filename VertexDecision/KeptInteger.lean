import VertexDecision.KeptPrice
import VertexDecision.KeptScale
import VertexDecision.TrialResult

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline DiskSection
open scoped Classical

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {V T U K R : Type} {r : T}
variable [Fintype R] [Fintype T] [Fintype K] [Fintype V] [Fintype U]
variable (A : Pins U K R)
variable (L : Outline V T A.plates.Label)
variable (agree : ∀ w, L.succ w = A.plates.walk w)
variable (sel : Nonroot r → Fin 3)
variable (order : Ordinary A.plates.Label sel → Bool)
variable (count : Fintype.card T + 2 = Fintype.card (Option A.plates.Label))
variable (pos : CoreV V A.plates.Label A.Bottom sel → V3)
variable (ends : Bool → A.plates.Label → Fin 3)
variable (which : Ordinary A.plates.Label sel → Row → Bool → Bool)
variable (G : Links T (Nonroot r))
variable (M q t δ : ℝ) (rank : UnitDisk A.plates.Label sel → ℝ)

local notation "sp" => A.plates.special
local notation "Bands" => A.plates.bands L agree
local notation "core" => L.coreFace sp sel order Bands count pos
local notation "cut" => splitEdge sp sel
local notation "pinAt" => L.pin sp sel order pos ends which
local notation "data" => L.Parameters sp sel order Bands count pos ends which G M q t δ rationals rank
local notation "Use" => L.shellUses sp sel order
local notation "Adj" => L.shellEdge sp sel order

local notation "DiskId" => UnitDisk A.plates.Label sel
local notation "EdgeId" => SurfaceE A.plates.Label sel
local notation "VertexId" => SurfaceV V A.plates.Label A.Bottom sel
local notation "CoreId" => CoreV V A.plates.Label A.Bottom sel
local notation "WallId" => CoreF U A.plates.Label sel
local notation "TileId" => IndexF U A.plates.Label sel


local notation "Actual" => L.shellFace sp sel order
local notation "Reading" => Seats.Reading U EdgeId DiskId

structure Witness (b : Batch DiskId) (v : VertexId → V3) (uses : TileId → VertexId → Prop) :
    Prop where
  valid : b.Valid M q core (rimPos sel pos) rank
  height : ∀ d, b.t d = t
  sphere : PolyhedralSphere (Actual b.sort Bands count (install sel pos b)) (install sel pos b)
    (Use b.sort Bands count) (Adj b.sort Bands count)
  incidence : uses = Use b.sort Bands count
  transfer : ∀ law : (VertexId → TileId → TileId → Prop) → Prop,
    Dilation.realizes (install sel pos b) (Use b.sort Bands count) law ↔ Dilation.realizes v uses law
  forward : A.Original sel pos → ∀ ρ : Reading, Seats.CutRanks b ρ →
    Arranged (L:=L) (special:=sp) (order:=order) (C:=Bands) (count:=count)
      (pos:=pos) (slotEnd:=ends) (which:=which) (G:=G) b ρ
  reverse : ∀ law : (VertexId → TileId → TileId → Prop) → Prop,
    Dilation.realizes v uses law → A.Original sel pos

local notation "IsWitness" => A.Witness L agree sel order count pos ends which G M q t rank

theorem printed_witness [DecidableEq DiskId] [DecidableEq EdgeId]
    {a : Alg.Printer DiskId EdgeId}
    {raw : CoreV V A.plates.Label A.Bottom sel → Alg.P}
    (low : Function.Surjective (L.base ∘ L.wall)) (p : data)
    (supported : A.Original sel pos → Starting cut core pinAt t M)
    (price : Prices a.bits pos M q t rank)
    (spec : a.Spec (L.structureGraph sp G sel order) cut core (rimPos sel pos) rank M q t)
    (he : ∀ x, Alg.embed (raw x) = pos x)
    (vs : List VertexId) (once : vs.Nodup) (all : ∀ x, x ∈ vs) :
    let x := Alg.outputInt (a.install raw) vs
    let v := ETR.spatial ∘ x
    ∃ b : Batch DiskId, b.sort = a.order ∧ IsWitness b v (Use a.order Bands count) := by
  obtain ⟨b,sort,pts,h,height,_,installed,forward⟩ := p.construct_printed_kept price spec he
  have sphere := A.sphere L agree sel order b.sort count low installed
  have inj := Branches.face_injective sphere
  rw [install_faces h] at inj
  have tr (law : (VertexId → TileId → TileId → Prop) → Prop) :
      Dilation.realizes (install sel pos b) (Use b.sort Bands count) law ↔
        Dilation.realizes (ETR.spatial ∘ Alg.outputInt (a.install raw) vs)
          (Use a.order Bands count) law := by
    have eq : Alg.embed ∘ (a.install raw) = install sel pos b := funext pts
    rw [← eq,sort]
    exact Dilation.outputInt_law _ once all _ _
  refine ⟨b,sort,h,height,sphere,by rw [sort],tr,?_,?_⟩
  · intro yes ρ ranks
    exact forward ρ ranks inj (supported yes)
  intro law z
  obtain ⟨d,conn,_⟩ := (tr law).mpr z
  exact p.extract h height A.plates rfl _ (A.plates.anchor L agree) d conn

theorem records_witness [DecidableEq DiskId] [DecidableEq EdgeId]
    [DecidableEq (Vertex V A.plates.Label sel)] [DecidableEq A.Bottom]
    (b : Records V A.plates.Label A.Bottom U sel)
    (low : Function.Surjective (L.base ∘ L.wall)) (p : data)
    (supported : A.Original sel pos → Starting cut core pinAt t M)
    (price : Prices b.bits pos M q t rank)
    (listed : b.Listed (L.coreUses sp sel order Bands count))
    (complete : b.net.Complete) (graph : b.net.G = L.structureGraph sp G sel order)
    (split : b.net.s = cut) (rim : b.rim = socket sel)
    (he : ∀ x, Alg.embed (b.pos x) = pos x)
    (hr : ∀ d, (b.rank d:ℝ) = rank d)
    (hm : (b.m:ℝ) = M) (hq : (b.q:ℝ) = q) (ht : (b.t:ℝ) = t)
    (vs : List CoreId) (all : ∀ x, x ∈ vs) :
    let x := b.outputPoint (b.names vs)
    let v := ETR.spatial ∘ x
    let u : TileId → VertexId → Prop := fun i j => j ∈ b.outputRow i
    ∃ c : Batch DiskId, c.sort = b.printer.order ∧ IsWitness c v u := by
  have spec := listed.spec complete graph split pos he (rim := rimPos sel pos)
    (fun d i => by rw [rim]; rfl) hr hm hq ht
  have eq : (fun (i : TileId) (j : VertexId) => j ∈ b.outputRow i) =
      Use b.printer.order Bands count := funext fun i => funext fun j =>
    propext (L.recorded_row sp sel order Bands count b rim listed i j)
  dsimp only
  rw [eq]
  exact A.printed_witness L agree sel order count pos ends which G M q t δ rank
    low p supported price spec he (b.names vs) (b.names_once vs) (b.names_all all complete)

end VertexDecision.Cap.Pins
