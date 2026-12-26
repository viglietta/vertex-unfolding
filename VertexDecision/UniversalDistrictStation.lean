import VertexDecision.UniversalDistrictPlan

noncomputable section
namespace VertexDecision.Universal.District
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read rate Member LeadsOf Address Parts endpiece)
open Distance (Routed Box Bounded near_iff)
open Wire (Sheet route)
open Ten.World (Pose)
open Ten.End (Range)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {D : Design Q (rate u)} {M : Sheet u h Q → Motion} {L : ℚ}
    {z : Slot} {i : Fin 8} {t : Build.Test} {k : Lattice.Parts Q}
    {A B : Set V2} {p x y c l r : V2} {b up key : Bool}
    {s d δ : ℝ} {S : LeadsOf u h Q}

open PhysicalHinge (Direct shift shift_view Installed)
open UniversalWrite (Spread)
open VertexDecision.Universal.Lattice (StationPart blockAt Leads)
variable {large : 10^9 ≤ u} {big : 40000 ≤ L} {a : Address Q} {g : Device.supported a}
    {Z : StationPart a → Pose} {v : StationPart a → V2}

def checkVelocity (z : Slot) (i : Fin 8) (j : Bool) : V2 := if j then inward z i else 0

theorem check_plan (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (small : Bounded D (1/100)) (f : z.used (n+3*m))
    (e : Build.code Q z i = some (.check t)) :
    Plan (a:=Lattice.address f e) D h large big (.inr ⟨t,rfl⟩) (PhysicalCheck.pose D z i 0)
      (checkVelocity z i) := by
  refine ⟨PhysicalCheck.oriented D z i 0,?_,?_,fun _ j => (List.not_mem_nil j).elim,?_⟩
  · intro j
    change Bool at j
    unfold fieldSet
    rw [placed_check]
    exact panel_window h large big small f e j
  · rintro (r|r) <;> change Fin 1 at r <;> fin_cases r
    · rfl
    change PhysicalCheck.pose D z i 0 true = shift (D.pos z.right)
    simp [PhysicalCheck.pose]
  intro j k ne
  change Bool at j k
  right
  refine ⟨fun _ ⟨_,m,_⟩ => List.not_mem_nil m,?_⟩
  unfold fieldSet
  rw [placed_check,placed_check]
  have v := PhysicalCheck.spread (Device.range large big) D f e
  cases j <;> cases k
  · exact (ne rfl).elim
  · exact v
  · exact v.swap
  exact (ne rfl).elim

theorem station (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (small : Bounded D (1/100)) (a : Address Q) (g : Device.supported a) :
    ∃ Z v, Plan D h large big g Z v := by
  rcases a with ⟨⟨⟨z,i,b⟩,d,f,c⟩,w⟩
  change b = true at w
  subst b
  change z.used (n+3*m) at f
  change Build.code Q z i = some d at c
  cases d with
  | check t =>
    exact ⟨_,_,check_plan h large big small f c⟩
  | hinge =>
    have j : i = 3 := Distance.hinge_index (Lattice.address f c) rfl
    subst i
    obtain ⟨Z,w⟩ := PhysicalHinge.station (L:=(L:ℝ)) large (by exact_mod_cast big)
      D (Lattice.address f c) rfl
    exact ⟨_,_,hinge_plan h large big small f c w⟩
  | bar long =>
    change Build.Device.bar long = .hinge ∨ ∃ t, Build.Device.bar long = .check t at g
    rcases g with m|⟨_,m⟩ <;> contradiction

theorem Plan.entry (P : Plan D h large big g Z v) (r : Leads u h a) (x : V2) :
    (Z (endpiece ⟨a,r⟩).2).view x = x + D.pos (Lattice.owner ⟨a,r⟩) := by
  rw [P.sockets,shift_view,add_comm]

theorem Plan.end_tile (P : Plan D h large big g Z v) (r : Leads u h a) :
    fieldSet h large big g Z (endpiece ⟨a,r⟩).2 = Awning.placed D large big ⟨a,r⟩ :=
  ((P.windows _).entrance ⟨a,r⟩ rfl).elim And.right (fun v => (v.1 rfl).elim)

end VertexDecision.Universal.District
