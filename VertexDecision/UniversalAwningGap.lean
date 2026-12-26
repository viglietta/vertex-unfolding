import VertexDecision.UniversalAwningCarried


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

def Far (A B : Set V2) := ∀ ⦃x y⦄, x ∈ convexHull ℝ A → y ∈ convexHull ℝ B → 23/100 ≤ dist x y

theorem Far.disjoint {A B : Set V2} (w : Far A B) :
    Disjoint (convexHull ℝ A) (convexHull ℝ B) := by
  apply Set.disjoint_left.mpr
  intro z i j
  have g := w i j
  norm_num at g

theorem tiles (small : Bounded D (1/100)) (p : Ready sense L v S) (q : Ready sense L w T)
    (ne : v ≠ w) : Far (stage D S) (stage D T) :=
  fun _ _ h₁ h₂ => (p.stage_bound small).gap (q.stage_bound small) (le_trans (by norm_num)
    (Distance.tile_spacing (fun k => ne (Block.injective k)))) h₁ h₂

theorem rails (small : Bounded D (1/100)) (ok : Decorated d L a) (ok' : Decorated d L a')
    (len : Short d L) (g : l ≤ d+3) (g' : l' ≤ d+3) (ne : e ≠ f) :
    Far (layer D sense L e d a b j l) (layer D sense L f d a' b' j' l') :=
  fun _ _ h₁ h₂ => (layer_bound small ok len g).gap (layer_bound small ok' len g')
    (le_trans (by norm_num) (Distance.rail_spacing (fun k => ne (Rail.middle k)))) h₁ h₂

theorem mixed (small : Bounded D (1/100)) (ok : Decorated d L a) (len : Short d L)
    (p : Ready sense L v S) (g : l ≤ d+3) (x : Block.cell v ≠ Rail.start e)
    (y : Block.cell v ≠ Rail.stop e) :
    Far (stage D S) (layer D sense L e d a b j l) :=
  fun _ _ h₁ h₂ => (p.stage_bound small).gap (layer_bound small ok len g)
    (le_trans (by norm_num) (Distance.mixed_spacing (Rail.adj e) x y)) h₁ h₂

theorem exterior (small : Bounded D (1/100)) (ok : Allowed d L a δ) (len : Short d L)
    (p : Ready sense L v S) (g : l ≤ d+2) :
    Disjoint (convexHull ℝ (layer D sense L e d a b j l)) (convexHull ℝ (stage D S)) := by
  by_cases x : Block.cell v = Rail.start e
  · exact p.remote ok (far:=false) x g
  by_cases y : Block.cell v = Rail.stop e
  · exact p.remote ok (far:=true) y g
  exact (mixed small ok.toDecorated len p (by omega : l ≤ d+3) x y).disjoint.symm

theorem central (small : Bounded D (1/100)) (ok : Decorated d L a) (len : Short d L)
    (p : Ready sense L v S) :
    Far (stage D S) (layer D sense L e d a b j (d+3)) ∨
    ∃ far, Distance.FramePin (Block.face u h v) (Rail.face e) (Rail.tip e far) ∧
      convexHull ℝ (layer D sense L e d a b j (d+3)) ∩ convexHull ℝ (stage D S) =
        {carry D (Rail.face e) (read u (Rail.tip e far))} := by
  have big : 40000 ≤ L := by exact_mod_cast ok.big
  by_cases x : Block.cell v = Rail.start e
  · exact .inr ⟨false,frame_pin (far:=false) x,p.hub big (far:=false) x⟩
  by_cases y : Block.cell v = Rail.stop e
  · exact .inr ⟨true,frame_pin (far:=true) y,p.hub big (far:=true) y⟩
  exact .inl (mixed small ok len p le_rfl x y)

theorem contact_iff (small : Bounded D (1/100)) (ok : Allowed d L a δ) (len : Short d L)
    (p : Ready sense L v S) (g : l ≤ d+3) :
    (convexHull ℝ (layer D sense L e d a b j l) ∩ convexHull ℝ (stage D S)).Nonempty ↔
      l = d+3 ∧ (route u h Q).board.adj (Regular.cell h v) (Regular.edge e) := by
  constructor
  · intro z
    by_cases c : l = d+3
    · subst l
      rcases central (e:=e) (b:=b) (j:=j) small ok.toDecorated len p with f|⟨_,a,_⟩
      · exact (Set.not_nonempty_iff_eq_empty.mpr (Set.disjoint_iff_inter_eq_empty.mp f.disjoint.symm) z).elim
      exact ⟨rfl,a.edge⟩
    have r := exterior (e:=e) (b:=b) (j:=j) small ok len p (show l ≤ d+2 by omega)
    exact (Set.not_nonempty_iff_eq_empty.mpr (Set.disjoint_iff_inter_eq_empty.mp r) z).elim
  rintro ⟨rfl,hx⟩
  obtain ⟨x,t⟩ := Distance.frame_adj.mp hx
  have r : Regular.paired (Regular.cell h v) (Regular.edge e) x := by
    rcases t with k|k
    · exact .inl ((route u h Q).old.pins _ k)
    exact .inr ((route u h Q).old.pins _ k)
  have eq : carry D (Block.face u h v) = carry D (Rail.face e) := by
    funext z
    simp only [carry,t.owners]
  have big : 40000 ≤ L := by exact_mod_cast ok.big
  rw [stage,layer,spine big,eq,
    StrictTree.move_inter (rigid D _) (show convexHull ℝ (main sense L e) ∩ convexHull ℝ (corners S) =
      {read u x} from p.roof.contact big r (Regular.active e))]
  exact Set.singleton_nonempty _

end VertexDecision.Universal.Awning

