import VertexDecision.TrialReduce
import VertexDecision.DiskReduction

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

private theorem transfer_bound {X : Type} {v w : Fintype X} {m : ℕ} {p : X → Prop}
    (h : @Flags.mass X v p ≤ m) : @Flags.mass X w p ≤ m := by
  rwa [Subsingleton.elim w v]

local notation "DiskId" => UnitDisk A.plates.Label sel
local notation "EdgeId" => SurfaceE A.plates.Label sel
local notation "VertexId" => SurfaceV V A.plates.Label A.Bottom sel
theorem integer_printed [DecidableEq DiskId] [DecidableEq EdgeId]
    {a : Alg.Printer DiskId EdgeId}
    {raw : CoreV V A.plates.Label A.Bottom sel → Alg.P}
    (low : Function.Surjective (L.base ∘ L.wall)) (p : data)
    (supported : A.Original sel pos → Starting cut core pinAt t M) (n : ℕ)
    (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ n)
    (price : Prices a.bits pos M q t rank)
    (spec : a.Spec (L.structureGraph sp G sel order) cut core (rimPos sel pos) rank M q t)
    (he : ∀ x, Alg.embed (raw x) = pos x)
    (vs : List VertexId) (once : vs.Nodup) (all : ∀ x, x ∈ vs) :
    let x := Alg.outputInt (a.install raw) vs
    let v := ETR.spatial ∘ x
    let f := L.shellFace sp sel order a.order C count v
    PolyhedralSphere f v (Use a.order C count) (Adj a.order C count) ∧
    (A.Original sel pos ↔ ∃ d : Development f, d.connected) ∧
    (∀ f, Flags.mass (Use a.order C count f) ≤ max n 8) ∧
    ETR.CoordBound x (Dilation.outputBits VertexId (diskBits a.bits (Nat.card DiskId))) ∧
    a.arithmeticWork ≤ Alg.Printer.arithmeticBudget (Fintype.card DiskId) a.bits
      (Alg.volume a.rows) := by
  obtain ⟨b,sort,pts,h,height,field,installed,forward⟩ := p.construct_printed price spec he
  have sphere := A.sphere L agree sel order b.sort count low installed
  have hf := forward (Branches.face_injective sphere)
  have back : (∃ d : Development (L.shellFace sp sel order b.sort C count (install sel pos b)),
      d.connected) → A.Original sel pos := by
    rintro ⟨d,conn⟩
    exact p.extract h height A.plates rfl _ (A.plates.anchor L agree) d conn
  have eq : Dilation.positions (Alg.encode (a.install raw)) = install sel pos b :=
    (Alg.encode_real _).trans (funext pts)
  have small : ∀ x, SmallRat3 (diskBits a.bits (Nat.card DiskId))
      (Alg.embed (a.install raw x)) := fun x => (pts x).symm ▸ field x
  unfold shellFace at sphere hf back
  rw [← eq,sort] at sphere hf back
  obtain ⟨valid,iff⟩ := Dilation.normalize (Alg.encode (a.install raw))
    (Shell.plate (A.plates.owner A.plates.root)) sphere
  dsimp only
  rw [Alg.outputInt_eq _ once all]
  refine ⟨valid,Iff.trans ⟨fun v => hf (supported v),back⟩ iff,?_,
    Dilation.bit_bound _ _ (Alg.encode_bound small),?_⟩
  · intro f
    exact transfer_bound (L.side_bound sp sel order a.order C count n plates f)
  · rw [← spec.complete.size]
    exact a.arithmetic_bound spec.complete

end VertexDecision.Cap.Pins
