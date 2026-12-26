import VertexDecision.TrialNames

namespace VertexDecision.DiskSection.Alg.Data
variable {A B D E F : Type} [DecidableEq D] [DecidableEq E]

def work (b : Data A B D E F) (n : ℕ) :=
  6*b.printer.arithmeticWork + 174*b.net.nodes.length*b.net.depthCharge +
    18*n + b.net.nodes.length*56*4*200 + volume b.printer.rows

def bound (n f d e v l : ℕ) :=
  let w := f*(1+v)
  6*Printer.arithmeticBudget d l w + 174*d*Network.depthBudget d e +
    18*n + d*56*4*200 + w

theorem work_bound [Fintype A] [Fintype B] (b : Data A B D E F) {uses : F → A ⊕ B → Prop}
    (p : b.Listed uses) (complete : b.net.Complete) (n : ℕ) :
    b.work n ≤ bound n b.faces.length b.net.nodes.length b.net.edges.length
      (Fintype.card (A ⊕ B)) b.bits := by
  have x := b.printer.arithmetic_bound complete
  have y := b.net.depth_bound complete
  have z := p.bound
  change b.printer.arithmeticWork ≤ Printer.arithmeticBudget b.net.nodes.length b.bits
    (volume b.printer.rows) at x
  unfold work bound
  dsimp only
  have t : Printer.arithmeticBudget b.net.nodes.length b.bits (volume b.printer.rows) ≤
      Printer.arithmeticBudget b.net.nodes.length b.bits (b.faces.length*(1+Fintype.card (A ⊕ B))) := by
    unfold Printer.arithmeticBudget
    gcongr
  have u := Nat.mul_le_mul_left (174*b.net.nodes.length) y
  omega

end VertexDecision.DiskSection.Alg.Data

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

theorem from_table [DecidableEq DiskId] [DecidableEq EdgeId]
    [DecidableEq (Vertex V A.plates.Label sel)] [DecidableEq A.Bottom]
    (b : Records V A.plates.Label A.Bottom U sel)
    (low : Function.Surjective (L.base ∘ L.wall)) (p : data)
    (supported : A.Original sel pos → Starting cut core pinAt t M) (n : ℕ)
    (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ n)
    (price : Prices b.bits pos M q t rank)
    (listed : b.Listed (L.coreUses sp sel order C count))
    (complete : b.net.Complete) (graph : b.net.G = L.structureGraph sp G sel order)
    (split : b.net.s = cut) (rim : b.rim = socket sel)
    (he : ∀ x, Alg.embed (b.pos x) = pos x)
    (hr : ∀ d, (b.rank d:ℝ) = rank d)
    (hm : (b.m:ℝ) = M) (hq : (b.q:ℝ) = q) (ht : (b.t:ℝ) = t)
    (vs : List CoreId) (all : ∀ x, x ∈ vs) :
    let x := b.outputPoint (b.names vs)
    let v := ETR.spatial ∘ x
    let u : TileId → VertexId → Prop := fun i j => j ∈ b.outputRow i
    let f := FaceOn v u
    PolyhedralSphere f v u (Adj b.printer.order C count) ∧
    (A.Original sel pos ↔ ∃ d : Development f, d.connected) ∧
    (∀ g, Flags.mass (u g) ≤ max n 8) ∧
    ETR.CoordBound x (Dilation.outputBits VertexId (diskBits b.bits (Nat.card DiskId))) ∧
    (∀ g, (b.outputRow g).Nodup) ∧
    b.work (b.names vs).length ≤ Alg.Data.bound (b.names vs).length b.faces.length
      b.net.nodes.length b.net.edges.length (Fintype.card CoreId) b.bits := by
  have spec := listed.spec complete graph split pos he (rim := rimPos sel pos)
    (fun d i => by rw [rim]; rfl) hr hm hq ht
  obtain ⟨geo,equiv,sides,size,_⟩ := A.integer_printed L agree sel order count pos ends which G
    M q t δ rank low p supported n plates price spec he (b.names vs) (b.names_once vs)
      (b.names_all all complete)
  have e : (fun (i : TileId) (j : VertexId) => j ∈ b.outputRow i) =
      Use b.printer.order C count := funext fun i => funext fun j =>
    propext (L.recorded_row sp sel order C count b rim listed i j)
  change PolyhedralSphere _ _ (fun (i : TileId) (j : VertexId) => j ∈ b.outputRow i) _ ∧ _
  dsimp only
  rw [e]
  refine ⟨geo,equiv,?_,size,L.recorded_once sp sel order C count b rim listed,
    b.work_bound listed complete _⟩
  intro i
  rw [show (fun j => j ∈ b.outputRow i) = Use b.printer.order C count i from congrFun e i]
  exact sides i

end VertexDecision.Cap.Pins
