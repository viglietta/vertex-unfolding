import VertexDecision.UniversalSouthHeight

noncomputable section
namespace VertexDecision.Universal.South
open Flare Trace Trace.Build Tilt Branches UniversalWrite
open VertexDecision.Array (Equation)
open Wire (Sheet route)
open VertexDecision.Universal.Lattice (rate)
open Decor (Sound Weld main anchor)
open Printer (PrintOrder)
open Fabric.Wide (part origin base seat)
open Ten.World (Pose)
open scoped Classical
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {sense : Sheet u h Q → Bool} {big : 40000 ≤ L}
    {S : TileTime.Stations L sense} {d : ℕ} {α : ℕ → Turn}
    {D : Design Q (rate u)} {G : Sheet u h Q → V2 → V2}
    {large : 10^9 ≤ u} {δ : ℝ} {M : Sheet u h Q → Motion}

open VertexDecision.Universal.Lattice (Address StationPart Parts LeadsOf endpiece blockAt read)
open TileTime (stations)
open Distance (Routed Bounded)
open Brace (Job)
open Printing (face pinAt Hook row)
open Ten.Opening (Allowed)
variable {a : Address Q} {Z : Lattice.Parts Q → Pose} {j : Job Q}

open Distance (Rail Block)
open Wire (Frame)
open Regular (cell)
variable {v : Distance.Block Q} {p : Pt} {r : Wire.Frame u h Q} {x : V2}

def jump : V2 := (7/8,7/8)

def Ends (r : List V2) :=
  (∃ l, r = 0 :: jump :: l) ∧ ∀ z ∈ r, z = 0 ∨ (7/8:ℝ) ≤ z.2

theorem Ends.left {r : List V2} (e : Ends r) : (0:V2) ∈ Lock.Plate.corners r := by
  obtain ⟨l,rfl⟩ := e.1
  exact List.mem_cons_self ..

theorem Ends.right {r : List V2} (e : Ends r) : jump ∈ Lock.Plate.corners r := by
  obtain ⟨l,rfl⟩ := e.1
  exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem ends (a : Regular.Mode) {t : ℝ} (s : Regular.Small t) :
    Ends ((Regular.tile t none none a none).map Regular.move) := by
  constructor
  · have u : Regular.move Regular.pin = 0 := sub_self _
    have v : Regular.move (Regular.turn Regular.pin) = jump := by
      ext <;> norm_num [jump,Regular.move,Regular.turn,Regular.pin]
    simp only [Regular.tile,show Regular.part t none = [Regular.pin] from rfl,
      List.map_cons,List.map_nil,List.cons_append,List.nil_append,u,v]
    exact ⟨_,rfl⟩
  intro z m
  obtain ⟨w,f,rfl⟩ := List.mem_map.mp m
  rcases Regular.mem.mp f with t|⟨w,t,rfl⟩|⟨w,t,rfl⟩|⟨w,t,rfl⟩
  · simp [Regular.part] at t
    exact .inl (by simp [Regular.move,t])
  · simp [Regular.part] at t
    right
    norm_num [Regular.move,t,Regular.pin,Regular.turn]
  · have z := (Regular.strip s t).1.2.2.2
    right
    simp only [Regular.move,Regular.turn,Prod.snd_sub,Regular.pin]
    linarith
  simp [Regular.part] at t
  right
  norm_num [Regular.move,t,Regular.pin,Regular.turn]

theorem list_ok (big : 40000 ≤ L) (S : TileTime.Stations L sense) :
    Ends (Fabric.Wide.part big S (start h Q)).rim ∧
    (Fabric.Wide.part big S (start h Q)).origin = Regular.offset (0,-12802) := by
  change Ends (Prong.slimList L sense (bottom Q)) ∧ _
  refine ⟨?_,rfl⟩
  have g : Compact.choice (Regular.mask sense (bottom Q)) = none := by
    cases e : Compact.choice (Regular.mask sense (bottom Q)) with
    | none => rfl
    | some i =>
      obtain ⟨a,b,_,_⟩ := Compact.chosen e
      fin_cases i <;> simp [Fin.reduceAdd,mask sense 0 (by decide),
        mask sense 1 (by decide),mask sense 3 (by decide)] at a b
  rw [Prong.slimList,Compact.rim,g]
  change Ends (Regular.rim _ _)
  unfold Regular.rim Regular.stock
  rw [mask sense 0 (by decide),mask sense 1 (by decide),mask sense 3 (by decide)]
  exact ends _ (Regular.small (by exact_mod_cast big))

theorem fixed (h : 0 < u) (D : Design Q (rate u)) :
    Drive.phaseAt h D (start h Q) = .fixed := rfl

theorem pose (fr : Canopy.Framed D big S G) (sm : Bounded D (1/100)) :
    (G (start h Q) 0).2 + 7/8 < -25604 + 1/2 ∧
    ∀ z, G (start h Q) z = G (start h Q) 0 + z := by
  let p := Block.face u h (bottom Q)
  change (G (.inl p) 0).2 + 7/8 < _ ∧ ∀ z, G (.inl p) z = G (.inl p) 0 + z
  rw [fr p]
  simp only [Canopy.position,PhysicalHinge.shift_view,add_zero]
  refine ⟨?_,fun _ => trivial⟩
  have w := (abs_le.mp (sm _ (Distance.owner_used p)).2).2
  change (D.pos (Distance.owner p) - (Fabric.Wide.part big S (start h Q)).origin).2 + 7/8 < _
  rw [(list_ok big S).2]
  norm_num [Regular.offset,Regular.pin,Trace.center]
  linarith

end VertexDecision.Universal.South
