import VertexDecision.UniversalAwningApproach


noncomputable section
namespace VertexDecision.Universal.Awning
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Wire (Sheet route)
open VertexDecision.Universal.Lattice (unit read)
open VertexDecision.Universal.Distance (Block Rail Box)
open Ten.World (Pose)
open Ten.Opening (Roof)
open scoped Classical
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {v w : Distance.Block Q} {e f : Rail u h Q}
    {x : XY} {p q : Pt} {i k : Sheet u h Q}


open Branches Ten.Opening
variable {d l : ℕ} {r δ : ℝ} {a : ℕ → Turn} {b j : Bool}
    {sense : Sheet u h Q → Bool} {z : V2}

open Distance (owner owner_used Bounded)
variable {s : ℝ} {D : Design Q s} {S : Tile (Regular.cell h v)}
    {T : Tile (Regular.cell h w)} {far : Bool} {l' : ℕ} {b' j' : Bool}
    {a' : ℕ → Turn} {δ' : ℝ}

open VertexDecision.Universal.Lattice (LeadsOf endpiece)

theorem at_stem (large : 10^9 ≤ u) (big : 40000 ≤ L) (a : Brace.Job Q) (up : Bool) :
    let P := Beam.panel h Q large big
    RoofAt P.sense L (a.tile h up .stem) (P.rest (a.tile h up .stem) rfl) := by
  intro P
  have e : P.rest (a.tile h up .stem) rfl = a.regular h big P.sense up (i:=.stem) trivial := by
    change (Beam.partAt (h:=h) large big ⟨a.name,.rack up .stem⟩ rfl).val = _
    unfold Beam.partAt
    split
    · rename_i t
      change Build.Device.bar a.long = .hinge ∨ ∃ t, Build.Device.bar a.long = .check t at t
      rcases t with t|⟨_,t⟩ <;> contradiction
    change (Beam.socket (h:=h) large big a (.rack up .stem) rfl).val = _
    simp [Beam.socket]
    rfl
  rw [e]
  exact rack_roof (y:=.stem) a big P.sense up trivial

abbrev endTile (large : 10^9 ≤ u) (big : 40000 ≤ L) (t : LeadsOf u h Q) :=
  (Beam.panel h Q large big).rest (.inr (endpiece t)) (Decor.end_off t)

theorem terminal (large : 10^9 ≤ u) (big : 40000 ≤ L) (t : LeadsOf u h Q) :
    RoofAt Beam.finalSense L (.inr (endpiece t)) (endTile large big t) := by
  by_cases e : Device.supported t.1
  · exact device_end (h:=h) (r:=endpiece t) large big e
  rcases t with ⟨⟨⟨⟨z,i,v⟩,d,f,g⟩,w⟩,r⟩
  change v = true at w
  subst v
  change z.used (n+3*m) at f
  change Build.code Q z i = some d at g
  cases d with
  | hinge => exact (e (.inl rfl)).elim
  | check k => exact (e (.inr ⟨k,rfl⟩)).elim
  | bar long =>
    let a : Brace.Job Q := ⟨z,i,long,f,g⟩
    rcases r with j|j
    · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
      exact at_stem (h:=h) large big a false
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    exact at_stem (h:=h) large big a true

abbrev last (t : LeadsOf u h Q) : Rail u h Q := .inr (.inr t)

def placed (D : Design Q s) (large : 10^9 ≤ u) (big : 40000 ≤ L) (t : LeadsOf u h Q) :=
  carry D (Wire.tail t) '' corners (endTile large big t)

theorem connection (large : 10^9 ≤ u) (big : 40000 ≤ L) (t : LeadsOf u h Q) :
    convexHull ℝ (layer D Beam.finalSense L (last t) d a b j (d+3)) ∩
      convexHull ℝ (placed D large big t) =
      {read u ((route u h Q).site t) + D.pos (Lattice.owner t)} := by
  rw [layer,spine big,placed,← Wire.owns]
  exact StrictTree.move_inter (rigid D (Wire.tail t))
    ((terminal large big t).contact big (Device.lead_pair h t.1 t.2) (Device.active t))

theorem fringes (large : 10^9 ≤ u) (big : 40000 ≤ L) (t : LeadsOf u h Q)
    (ok : Allowed d L a δ) (g : l ≤ d+2) :
    Disjoint (convexHull ℝ (layer D Beam.finalSense L (last t) d a b j l))
      (convexHull ℝ (placed D large big t)) := by
  rw [layer,retarget big true,placed]
  exact carries D (Wire.tail t) ((terminal large big t).avoids
    (Device.lead_pair h t.1 t.2) (Device.active t) ok _ _ _ g)

end VertexDecision.Universal.Awning

