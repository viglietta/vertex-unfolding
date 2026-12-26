import VertexDecision.UniversalRegularMounted
import VertexDecision.UniversalFabricRoof

noncomputable section
namespace VertexDecision.Universal.Brace
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Bar.Node
open VertexDecision.Universal.Wire (Sheet route)
open VertexDecision.Universal.Lattice (unit)
open Fabric (view course course_step)
open Fabric.Tines (rack rackPoint)
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {up : Bool} {i j : Bar.Node} {x c : XY} {L : ℚ}

def Plain : Bar.Node → Prop
  | .stem => True
  | .arm _ j => j.val % 2 = 1 ∧ j.val < 17
  | _ => False

def after : Bar.Node → Bar.Node
  | .arm b j => .arm b ⟨(j.val+1)%18,Nat.mod_lt _ (by decide)⟩
  | _ => .inlet

def axis (p : Pt) : Fin 4 :=
  if p.1 = 1 then 1 else if p.1 = -1 then 3 else if p.2 = 1 then 2 else 0

theorem axis_ok {p : Pt} (a : step 0 p) : realPt p = Regular.axis (axis p) := by
  have b := Trunk.near_iff.mpr a
  simp only [Trunk.neighbors,List.mem_cons,List.not_mem_nil,or_false] at b
  rcases b with rfl|rfl|rfl|rfl <;> norm_num [axis,Regular.axis,Regular.spin,Regular.turn,realPt]

def head (up : Bool) (i : Bar.Node) := -course up (Bar.parent i)
def foot (up : Bool) (i : Bar.Node) := course up (after i)
def loc (up : Bool) (i : Bar.Node) :=
  SocketBlock.post up i - Lattice.along 8750000 (head up i)
def outer (up : Bool) (i : Bar.Node) := SocketBlock.post up (after i)

def Box (d e : XY) :=
  |d.1-e.1| ≤ 2000000 ∧ |d.2-e.2| ≤ 2000000

instance (d e : XY) : Decidable (Box d e) := by unfold Box; infer_instance

def Verified (up : Bool) (i : Bar.Node) : Prop :=
  axis (head up i) ≠ axis (foot up i) ∧
  outer up i = loc up i + Lattice.along 8750000 (foot up i) ∧
  ∀ y ∈ SocketBlock.corners up i,
    y = SocketBlock.post up i ∨ y = outer up i ∨ Box y (loc up i)

instance (up : Bool) (i : Bar.Node) : Decidable (Verified up i) := by unfold Verified; infer_instance

theorem verified (up : Bool) (a : Plain i) : Verified up i := by
  cases i with
  | stem => cases up <;> decide
  | arm b j =>
    fin_cases j
    all_goals simp [Plain] at a
    all_goals cases up <;> cases b <;> decide
  | _ => contradiction

theorem head_step (up : Bool) (i : Bar.Node) : step 0 (head up i) := by
  have t := course_step up (Bar.parent i)
  simpa [step,head] using t

theorem passive (a : Plain i) : Decor.short i = false := by
  cases i with
  | stem => rfl
  | arm b j =>
    change j.val % 2 = 1 ∧ _ at a
    simp [Decor.short,a.1]
  | _ => contradiction

theorem next (a : Plain i) : after i ≠ .stem ∧ Bar.parent (after i) = i := by
  cases i with
  | stem => decide
  | arm b j =>
    change _ ∧ j.val < 17 at a
    simp [after,Bar.parent,Nat.mod_eq_of_lt (by omega : j.val+1 < 18)]
  | _ => contradiction

theorem following (a : Plain i) (k : j ≠ .stem) (f : Bar.parent j = i) : j = after i := by
  subst i
  cases j with
  | stem => contradiction
  | inlet => rfl
  | fork => contradiction
  | arm b l =>
    by_cases t : l.val = 0
    · simp [Bar.parent,t,Plain] at a
    simp [Bar.parent,t,after,Fin.ext_iff]
    omega

end VertexDecision.Universal.Brace

