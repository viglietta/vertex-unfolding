import VertexDecision.UniversalProngBlock

noncomputable section
namespace VertexDecision.Universal.Prong
open Flare Trace.Build Tilt
open Trace hiding pin
open Ten.World (Pose)
open Fabric.Tines (point shape pin outline)
open Lock.Plate (StrictSide)
open scoped Classical
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {T : Pose} {r : ℝ} {L : ℚ} {p q : Pt}

open VertexDecision.Array (Equation)
open VertexDecision.Universal.Distance (Block)
open VertexDecision.Universal.Lattice (unit)
open Fabric.Tines (ray rack)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v : Distance.Block Q}

def Possible (xs : List V2) (a : V2) :=
  ∃ (s w : ℝ) (c : V2 → ℝ) (f : V2 → P2), 0 < s ∧ PatternFit xs s w c f ∧
    (∀ x ∈ Lock.Plate.corners xs, c x ≤ w) ∧ Ahead xs f a

theorem Ready.possible {xs : List V2} {a : V2} (h : Ready T r xs a) : Possible xs a :=
  ⟨1,3/4,_,_,zero_lt_one,h.1,fun x _ => (own T r x).2,h.2⟩

theorem possible_iff (big : (40000:ℚ) ≤ L) (e : Trace.step p q) (flip : Bool)
    (j : Option Bool) :
    let T := Fabric.view e flip false
    Possible (outline T L) (point T L (pin j)) ↔ j = none := by
  refine ⟨?_,fun h => h.symm ▸ (mounted big e flip).possible⟩
  rintro ⟨s,w,c,f,p,a,o,r⟩
  exact stem_only (by exact_mod_cast big : (40000:ℝ) ≤ L) p a o j r

def position (h : 0 < u) (v : Distance.Block Q) (q : Pt) :=
  atCorner (Fabric.Tines.shift (Bough.pose h v) (Block.cell v)) (unit u)⁻¹
    (Trunk.post u (Block.cell v) q)

theorem stem_eq (h : 0 < u) (v : Distance.Block Q) :
    realPt (Bough.stem h v - Block.cell v) = ray (Bough.pose h v) none := by
  simp [Bough.pose,ray,Fabric.view,Fabric.hand,Fabric.shaft]

theorem regular (h : 0 < u) (v : Distance.Block Q) (big : 40000 ≤ L) :
    Ready (Bough.pose h v) L (Regular.fork h v big).rim (position h v (Bough.stem h v)) := by
  unfold position
  rw [Fabric.Tines.post _ (L:ℝ) h (stem_eq h v)]
  exact mounted big (Bough.leg h v) false

theorem regular_iff (big : 40000 ≤ L) (e : Trace.step (Block.cell v) q)
    (a : Block.dirs u h v q) :
    Possible (Regular.fork h v big).rim (position h v q) ↔ q = Bough.stem h v := by
  refine ⟨?_,fun t => t.symm ▸ (regular h v big).possible⟩
  obtain ⟨j,r⟩ := Bough.faces h v _ e a
  unfold position
  rw [Fabric.Tines.post _ (L:ℝ) h r]
  intro k
  have z := (possible_iff big (Bough.leg h v) false j).mp k
  rw [z,← stem_eq] at r
  simp only [realPt,Prod.mk.injEq,Int.cast_inj] at r
  exact sub_left_inj.mp (Prod.ext r.1 r.2)

theorem regular_cost (e : Trace.step (Block.cell v) q) (a : Block.dirs u h v q) :
    budget (Bough.pose h v) r (position h v q) = 6/25 := by
  obtain ⟨j,p⟩ := Bough.faces h v _ e a
  unfold position
  rw [Fabric.Tines.post _ r h p,occupied]

def fixed (_h : 0 < u) (a : Brace.Job Q) (up flip : Bool) (i : Bar.Node) :=
  atCorner (Fabric.Tines.rackShift up flip u (a.hub u up)) (unit u)⁻¹ (a.pin u up i)

theorem brace (h : 0 < u) (a : Brace.Job Q) (big : 40000 ≤ L) (up flip : Bool) :
    Ready (rack up flip) L (a.fork h big up flip).rim (fixed h a up flip .fork) := by
  unfold fixed Brace.Job.pin Brace.atPin
  erw [Fabric.Tines.rackCorner (L:ℝ) h _ up flip none]
  exact mounted big (Fabric.Tines.near up) flip

theorem arm (h : 0 < u) (a : Brace.Job Q) (big : 40000 ≤ L) (up flip b : Bool) :
    ¬ Possible (a.fork h big up flip).rim (fixed h a up flip (.arm b 0)) := by
  unfold fixed Brace.Job.pin Brace.atPin
  erw [Fabric.Tines.rackCorner (L:ℝ) h _ up flip (some b)]
  intro k
  have ne := (possible_iff big (Fabric.Tines.near up) flip
    (some (b ^^ (up ^^ flip)))).mp k
  contradiction

theorem brace_cost (h : 0 < u) (a : Brace.Job Q) (up flip : Bool) (j : Option Bool) :
    budget (rack up flip) r (fixed h a up flip (j.elim .fork (fun b => .arm b 0))) = 6/25 := by
  unfold fixed Brace.Job.pin Brace.atPin
  erw [Fabric.Tines.rackCorner r h _ up flip j,occupied]

end VertexDecision.Universal.Prong

