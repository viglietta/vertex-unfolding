import VertexDecision.LinkPrinter
import VertexDecision.StitchPairs
import VertexDecision.KeptInteger

noncomputable section
namespace VertexDecision.LinkGuard
open Flare Cap Cap.Outline DiskSection DiskSection.Stitches

variable {F : Type}

private def four (x a y c : F) (xy : x ≠ y) (ac : a ≠ c)
    (xa : x ≠ a) (xc : x ≠ c) (ya : y ≠ a) (yc : y ≠ c) : Fin 4 ↪ F where
  toFun := ![x,a,y,c]
  inj' := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl |
      (simp at e; grind)

variable {V T P B U : Type} {r : T} {sel : Nonroot r → Fin 3}
variable {b : Batch (UnitDisk P sel)} {walls : CoreF U P sel → V3 → Prop}
variable {pos : CoreV V P B sel → V3} {v : Development (b.faces walls)}

theorem RimOnly.isolated (old : ∀ f p, walls f p → ∃ x, pos x = p)
    (safe : RimOnly pos v) : Isolated v := by
  intro p x y a c i j fa fc ga gc
  obtain ⟨t,rfl⟩ := old x p i.2.1
  let f := four _ _ _ _ i.1 j.1 fa fc ga gc
  exact safe.core t f x y rfl rfl ⟨i,j⟩

end VertexDecision.LinkGuard

namespace VertexDecision.Cap.Pins
open Flare Outline DiskSection LinkGuard DiskSection.Stitches
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 300000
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



omit [Fintype V] in
theorem isolated_batch (p : data) (b : Batch DiskId) (h : b.Valid M q core (rimPos sel pos) rank)
    (height : ∀ i, b.t i = t) :
    ∀ v : Development (b.faces core), v.connected → Isolated v := by
  have g := A.core_order L agree sel order count pos ends which G M q t δ rank p b h height
  have e : install sel pos b ∘ original sel = pos := funext (install_old sel pos b)
  change ∀ d : Development (L.shellFace sp sel order b.sort C count (install sel pos b)),
    d.connected → RimOnly (install sel pos b ∘ original sel) d at g
  rw [install_faces h,e] at g
  intro v conn
  exact RimOnly.isolated (fun _ _ j => by obtain ⟨x,_,m⟩ := j; exact ⟨x,m⟩) (g v conn)

theorem isolated_witness (p : data)
    {b : Batch DiskId} {pts : VertexId → V3} {uses : TileId → VertexId → Prop}
    (w : A.Witness L agree sel order count pos ends which G M q t rank b pts uses)
    (v : Development (b.faces core)) (conn : v.connected) : Isolated v :=
  A.isolated_batch L agree sel order count pos ends which G M q t δ rank p b
    w.valid w.height v conn

end VertexDecision.Cap.Pins
