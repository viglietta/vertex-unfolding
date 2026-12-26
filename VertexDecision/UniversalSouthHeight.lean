import VertexDecision.UniversalSouthChannel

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

def start (h : 0 < u) (Q : Fin m → Equation (Fin n)) := Regular.cell h (bottom Q)

def High (A : Set V2) := ∀ z ∈ A, (-25604:ℝ) + 1/2 < z.2

theorem lower {v : V2} {q : ℝ} {A : Set V2} (b : Distance.Box v q A)
    (k : -25604 + 1/2 + q < v.2) : High A := by
  intro z m
  have g := b z m
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq,abs_le,abs_le] at g
  linarith only [k,g.2.1]

theorem station_high {A : Set V2} {k : Lattice.Parts Q} (w : District.Window D h large big k A) :
    High A :=
  lower w.bounds (lt_of_lt_of_le (by norm_num) (apartment k.1))

theorem rail_high (e : Distance.Rail u h Q) {A : Set V2}
    (b : Distance.Box (Awning.mid e) (9/40+1/100) A) : High A := by
  have k : (-25603:ℝ) ≤ (Awning.mid e).2 := by
    change (-25603:ℝ) ≤ (((Rail.start e).2 + (Rail.stop e).2 : ℤ):ℝ)
    exact_mod_cast channel e
  exact lower b (lt_of_lt_of_le (by norm_num) k)

theorem tile_high (sm : Bounded D (1/100)) (fr : Canopy.Framed D big S G)
    (p : Frame u h Q) (ne : Sum.inl p ≠ start h Q) : High (face big S G (.inl p)) := by
  rw [fr.placed,Canopy.core_eq,Canopy.face]
  rcases Distance.frame_cases p with ⟨v,rfl⟩|⟨e,rfl⟩
  · have f : v ≠ bottom Q := fun e => ne (by subst v; rfl)
    have y : (-12801:ℝ) ≤ (Block.cell v).2 := by
      have l := (low v).1
      have b : (Block.cell v).2 ≠ -12802 := fun e => f ((low v).2 e)
      have z : (-12801:ℤ) ≤ (Block.cell v).2 := by omega
      exact_mod_cast z
    apply lower (Awning.shift _ sm (Canopy.size big S v))
    change -25604 + 1/2 + (7/8 + 1/100) < 2 * ((Block.cell v).2:ℝ)
    linarith
  apply rail_high e
  apply Awning.shift _ sm
  change Distance.Box _ _ (Canopy.marks big S (Regular.edge e))
  rw [Canopy.link]
  exact Awning.link_box big

theorem chain_high (sm : Bounded D (1/100)) (fr : Canopy.Framed D big S G)
    (ok : Allowed d L α δ) (len : Awning.Short d L)
    {p : Frame u h Q} {y : XY} (k : Hook (.inl p) y) (j : Bool) {l : ℕ} (t : l ≤ d+2) :
    High (row big S G d α (.inl p) k.live y j l) := by
  rw [fr.covers]
  obtain ⟨e,b,rfl,rfl⟩ := Canopy.locate k.live (Canopy.hooked k)
  rw [Canopy.extra_eq]
  exact rail_high e (Awning.layer_bound sm ok.toDecorated len (by omega))

theorem elevated (large : 10^9 ≤ u) (big : 40000 ≤ L) (tr : Routed D M)
    (ok : Allowed d L α δ) (len : Awning.Short d L) :
    let S := stations h Q large big
    ∃ G, Printing.Main big S D G ∧ Printing.Outliers big S G d α ∧
      Canopy.Framed D big S G ∧
      (∀ i, i ≠ start h Q → High (face big S G i)) ∧
      ∀ i y (k : Hook i y) j l, l ≤ d+2 → High (row big S G d α i k.live y j l) := by
  intro s
  obtain ⟨Z,T⟩ := Floor.team h large big tr.small
  have F : Canopy.Framed D big s (Floor.place D h large big Z) := fun _ => rfl
  have w := T.rows tr.small ok len
  refine ⟨_,F.main tr ok len (T.inside tr.small),F.outliers tr ok len (T.window tr.small) w,F,?_,?_⟩
  · rintro (p|k) ne
    · exact tile_high tr.small F p ne
    exact station_high (T.window tr.small k)
  rintro (p|k) y r j l t
  · exact chain_high tr.small F ok len r j t
  exact station_high (w.windows k y r j l t)

end VertexDecision.Universal.South
