import VertexDecision.LinkScale
import VertexDecision.TrialResult

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline DiskSection LinkGuard
open scoped Classical

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 210000
set_option Elab.async false

variable {V T U K R : Type} {r : T}
variable [Fintype R] [Fintype T] [Fintype V] [Fintype U]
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
local notation "C" => A.plates.bands L agree
local notation "core" => L.coreFace sp sel order C count pos
local notation "cut" => splitEdge sp sel
local notation "pinAt" => L.pin sp sel order pos ends which
local notation "data" => L.Parameters sp sel order C count pos ends which G M q t δ rationals rank
local notation "Use" => L.shellUses sp sel order
local notation "Adj" => L.shellEdge sp sel order

local notation "DiskId" => UnitDisk A.plates.Label sel
local notation "EdgeId" => SurfaceE A.plates.Label sel
local notation "VertexId" => SurfaceV V A.plates.Label A.Bottom sel
local notation "CoreId" => CoreV V A.plates.Label A.Bottom sel
local notation "WallId" => CoreF U A.plates.Label sel
local notation "TileId" => IndexF U A.plates.Label sel


private theorem far_type {X E : Type} {a b : Fintype E} {u v : Fintype X} {m l z : ℝ}
    (h : 2*m*@Shell.range X E u a l ≤ z) : 2*m*@Shell.range X E v b l ≤ z := by
  rwa [Subsingleton.elim v u,Subsingleton.elim b a]

private theorem clear_type {X E D : Type} {a b : Fintype E} {u v : Fintype X} {m l : ℝ} {s : E}
    {w : Shell.Core X E → V3 → Prop} {rim : D → Fin 3 → V3}
    (h : @Shell.Clear X E D u a m l w rim s) : @Shell.Clear X E D v b m l w rim s := by
  rwa [Subsingleton.elim v u,Subsingleton.elim b a]

omit [Fintype V] in
theorem core_order (p : data)
    (b : Batch DiskId) (h : b.Valid M q core (rimPos sel pos) rank)
    (height : ∀ i, b.t i = t) :
    CoreSafe sel (install sel pos b) (Use b.sort C count) := by
  have far (i) : 2*M*Shell.range U EdgeId δ ≤ b.t i := by
    rw [height]
    exact far_type p.far
  have g := on_original p.core h G p.spans A.plates rfl _ (A.plates.anchor L agree) (clear_type p.clear) (fun i => far_type (far i))
  have e : install sel pos b ∘ original sel = pos := funext (install_old sel pos b)
  unfold CoreSafe
  rw [e]
  exact g

theorem printer_order [DecidableEq DiskId] [DecidableEq EdgeId]
    {a : Alg.Printer DiskId EdgeId}
    {raw : CoreId → Alg.P} (p : data)
    (price : Prices a.bits pos M q t rank)
    (spec : a.Spec (L.structureGraph sp G sel order) cut core (rimPos sel pos) rank M q t)
    (he : ∀ x, Alg.embed (raw x) = pos x)
    (vs : List VertexId) (once : vs.Nodup) (all : ∀ x, x ∈ vs) :
    CoreSafe sel (ETR.spatial ∘ Alg.outputInt (a.install raw) vs) (Use a.order C count) := by
  obtain ⟨b,sort,pts,h,height,_⟩ := p.construct_printed price spec he
  have r := A.core_order L agree sel order count pos ends which G M q t δ rank p b h height
  have eq : Dilation.positions (Alg.encode (a.install raw)) = install sel pos b :=
    (Alg.encode_real _).trans (funext pts)
  rw [sort,← eq] at r
  rw [Alg.outputInt_eq _ once all]
  exact CoreSafe.integer _ r

theorem table_order [DecidableEq DiskId] [DecidableEq EdgeId]
    [DecidableEq (Vertex V A.plates.Label sel)] [DecidableEq A.Bottom]
    (b : Records V A.plates.Label A.Bottom U sel)
    (p : data) (price : Prices b.bits pos M q t rank)
    (listed : b.Listed (L.coreUses sp sel order C count))
    (complete : b.net.Complete) (graph : b.net.G = L.structureGraph sp G sel order)
    (split : b.net.s = cut) (rim : b.rim = socket sel)
    (he : ∀ x, Alg.embed (b.pos x) = pos x)
    (hr : ∀ d, (b.rank d:ℝ) = rank d)
    (hm : (b.m:ℝ) = M) (hq : (b.q:ℝ) = q) (ht : (b.t:ℝ) = t)
    (vs : List CoreId) (all : ∀ x, x ∈ vs) :
    CoreSafe sel (ETR.spatial ∘ b.outputPoint (b.names vs)) (fun i j => j ∈ b.outputRow i) := by
  have spec := listed.spec complete graph split pos he (rim := rimPos sel pos)
    (fun d i => by rw [rim]; rfl) hr hm hq ht
  have e : (fun (i : TileId) (j : VertexId) => j ∈ b.outputRow i) =
      Use b.printer.order C count := funext fun i => funext fun j =>
    propext (L.recorded_row sp sel order C count b rim listed i j)
  rw [e]
  exact A.printer_order L agree sel order count pos ends which G M q t δ rank p price spec
    he (b.names vs) (b.names_once vs) (b.names_all all complete)

end VertexDecision.Cap.Pins
