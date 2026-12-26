import VertexDecision.DiskInstall
import VertexDecision.DiskSizes
import VertexDecision.SurfaceCycles

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline DiskSection
open scoped Classical

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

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

def Original : Prop :=
  ∃ d : Development (FaceOn (outlineFloor pos) A.plates.uses), d.connected ∧
    ∀ k, d.place (A.plates.graph.left k) (outlineFloor pos (A.plates.point (A.plates.left k))) =
      d.place (A.plates.graph.right k) (outlineFloor pos (A.plates.point (A.plates.left k)))

theorem disk_reduction (low : Function.Surjective (L.base ∘ L.wall)) (p : data) :
    ∃ (b : Batch (UnitDisk A.plates.Label sel)),
    let v := install sel pos b
    let f := L.shellFace sp sel order b.sort C count v
    (∀ x, Over rationals (v x)) ∧
    PolyhedralSphere f v (Use b.sort C count) (Adj b.sort C count) ∧
    (Starting cut core pinAt t M → ∃ d : Development f, d.connected) ∧
    ((∃ d : Development f, d.connected) → A.Original sel pos) := by
  obtain ⟨b,h,height,field,installed,forward⟩ := p.construct
  have sphere := A.sphere L agree sel order b.sort count low installed
  refine ⟨b,field,sphere,forward (Branches.face_injective sphere),?_⟩
  rintro ⟨d,conn⟩
  exact p.extract h height A.plates rfl _ (A.plates.anchor L agree) d conn

theorem integer_reduction (low : Function.Surjective (L.base ∘ L.wall)) (p : data)
    (supported : A.Original sel pos → Starting cut core pinAt t M) :
    ∃ (chart : Chart A.plates.Label sel) (x : SurfaceV V A.plates.Label A.Bottom sel → ETR.Point),
      let v := ETR.spatial ∘ x
      let f := L.shellFace sp sel order chart C count v
      PolyhedralSphere f v (Use chart C count) (Adj chart C count) ∧
      (A.Original sel pos ↔ ∃ d : Development f, d.connected) := by
  obtain ⟨b,h,sphere,fwd,back⟩ := A.disk_reduction L agree sel order count pos ends which
    G M q t δ rank low p
  obtain ⟨x,hx⟩ := rational_input _ h
  unfold shellFace at sphere fwd back
  rw [← hx] at sphere fwd back
  obtain ⟨valid,iff⟩ := Dilation.normalize x (Shell.plate (A.plates.owner A.plates.root)) sphere
  exact ⟨b.sort,_,valid,Iff.trans ⟨fun v => fwd (supported v),back⟩ iff⟩

private theorem transfer_bound {X : Type} {v w : Fintype X} {m : ℕ} {p : X → Prop}
    (h : @Flags.mass X v p ≤ m) : @Flags.mass X w p ≤ m := by
  rwa [Subsingleton.elim w v]

theorem integer_bounded (low : Function.Surjective (L.base ∘ L.wall)) (p : data)
    (supported : A.Original sel pos → Starting cut core pinAt t M) (n : ℕ)
    (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ n) :
    ∃ (chart : Chart A.plates.Label sel) (x : SurfaceV V A.plates.Label A.Bottom sel → ETR.Point),
      let v := ETR.spatial ∘ x
      let f := L.shellFace sp sel order chart C count v
      PolyhedralSphere f v (Use chart C count) (Adj chart C count) ∧
      (A.Original sel pos ↔ ∃ d : Development f, d.connected) ∧
      (∀ f, Flags.mass (Use chart C count f) ≤ max n 8) := by
  obtain ⟨chart,x,sphere,iff⟩ := A.integer_reduction L agree sel order count pos ends which
    G M q t δ rank low p supported
  refine ⟨chart,x,sphere,iff,?_⟩
  intro f
  exact transfer_bound (L.side_bound sp sel order chart C count n plates f)

end VertexDecision.Cap.Pins
