import VertexDecision.UniversalDistrict
import VertexDecision.UniversalDriveBend

noncomputable section
namespace VertexDecision.Universal.Garage
open Flare Trace.Build UniversalWrite
open Trace (Slot focus)
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read unit rate LeadsOf endpiece)
open Brace (Job)
open Bar (Node)
open SocketBlock (Piece)
open Wire (Sheet route)
open Distance (Box Bounded near_iff)
open Ten.Opening (Allowed)
open Ten.World (Pose)
open Branches (Turn)
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {up b f k : Bool} {D : Design Q (rate u)} {j : Job Q} {L : ℚ}
    {large : 10^9 ≤ u} {big : 40000 ≤ L} {i r : Node} {x y c : V2}
    {A B : Set V2} {a : ℕ → Turn} {N w : ℕ} {δ : ℝ}

def front (i : Node) := i = .arm false 17 ∨ i = .arm true 17
instance (i : Node) : Decidable (front i) := by unfold front; infer_instance

def dock (up : Bool) (i : Node) : XY :=
  if Decor.short i then SocketBlock.post up i + Lattice.along 1250000 (Fabric.course up i)
  else Brace.loc up i

def size (i : Node) : ℤ := if Decor.short i then 2250000 else 8750000

structure Frame where
  l : ℤ
  r : ℤ
  d : ℤ
  t : ℤ

def frame (up : Bool) (i : Node) : Frame :=
  if front i then
    if i = .arm false 17 then ⟨0,30000000,-30000000,30000000⟩
    else ⟨-30000000,0,-30000000,30000000⟩
  else
    let z := dock up i
    let w := size i
    ⟨z.1-w,z.1+w,z.2-w,z.2+w⟩

def gap (a b : Frame) := a.r < b.l ∨ b.r < a.l ∨ a.t < b.d ∨ b.t < a.d
instance (a b : Frame) : Decidable (gap a b) := by unfold gap; infer_instance

def exterior (up : Bool) (i : Node) :=
  let a := frame up i
  a.r ≤ -20000000 ∨ 20000000 ≤ a.l ∨ if up then 40000000 ≤ a.d else a.t ≤ -40000000

instance (up : Bool) (i : Node) : Decidable (exterior up i) := by unfold exterior; infer_instance

def inDeck (up : Bool) (i : Node) :=
  let a := frame up i
  (-70000000) ≤ a.l ∧ a.r ≤ 70000000 ∧
    (if up then -30000000 ≤ a.d ∧ a.t ≤ 108750000 ∧ (i = .stem ∨ a.t ≤ 93000000)
    else -108750000 ≤ a.d ∧ a.t ≤ 30000000 ∧ (i = .stem ∨ -93000000 ≤ a.d)) ∧
    (front i ∨ exterior up i)
instance (up : Bool) (i : Node) : Decidable (inDeck up i) := by unfold inDeck; infer_instance

theorem zones (up : Bool) (i : Node) : inDeck up i := by
  cases up <;> cases i with
  | arm b t => cases b <;> fin_cases t <;> decide
  | _ => decide

def adjacent (i r : Node) :=
  (i ≠ .stem ∧ Bar.parent i = r) ∨ (r ≠ .stem ∧ Bar.parent r = i)

instance (i r : Node) : Decidable (adjacent i r) := by unfold adjacent; infer_instance

set_option maxHeartbeats 4000000 in
theorem grid (up : Bool) (i r : Node) :
    i = r ∨ front i ∧ front r ∨ adjacent i r ∨ gap (frame up i) (frame up r) := by
  revert r
  cases up <;> cases i with
  | arm b t => cases b <;> fin_cases t <;> decide +kernel
  | _ => decide +kernel

def Inside (a : Frame) (c x : V2) : Prop :=
  a.l/10000000 + c.1 ≤ x.1 ∧ x.1 ≤ a.r/10000000 + c.1 ∧
  a.d/10000000 + c.2 ≤ x.2 ∧ x.2 ≤ a.t/10000000 + c.2

theorem separate {p q : Frame} (g : gap p q) (l : Inside p c x) (r : Inside q c x) : False := by
  unfold Inside at l r
  rcases g with v|v|v|v
  · linarith only [l,r,show (p.r:ℝ) < q.l by exact_mod_cast v]
  · linarith only [l,r,show (q.r:ℝ) < p.l by exact_mod_cast v]
  · linarith only [l,r,show (p.t:ℝ) < q.d by exact_mod_cast v]
  linarith only [l,r,show (q.t:ℝ) < p.d by exact_mod_cast v]

end VertexDecision.Universal.Garage

