import VertexDecision.UniversalCanopyBase

noncomputable section
namespace VertexDecision.Universal.Canopy
open Flare Trace Trace.Build Tilt
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Wire (Sheet Frame route)
open VertexDecision.Universal.Lattice (unit read rate)
open Distance (Block Rail Box FramePin Bounded Routed)
open Ten.World (Pose)
open Branches Ten.Opening
open Awning (carry layer Short Far chart)
open scoped Classical
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {v w : Distance.Block Q} {e f : Rail u h Q} {x y : XY}
    {i k : Sheet u h Q} {sense : Sheet u h Q → Bool} {S : TileTime.Stations L sense}
    {big : 40000 ≤ L} {large : 10^9 ≤ u} {s δ ε : ℝ} {D : Design Q s}
    {p q : Frame u h Q} {M : Sheet u h Q → Motion} {A B : Set V2}
    {b j b' j' : Bool} {d l l' : ℕ} {a : ℕ → Turn}

theorem tile_bound (small : Bounded D (1/100)) (v : Distance.Block Q) :
    Box (Trace.center (Block.cell v)) (7/8+1/100) (face D big S (Block.face u h v)) :=
  Awning.shift _ small (size big S _)

theorem rail_bound (small : Bounded D (1/100)) (e : Rail u h Q) :
    Box (Awning.mid e) (9/40+1/100) (face D big S (Rail.face e)) := by
  apply Awning.shift _ small
  rw [show (Sum.inl (Rail.face e) : Sheet u h Q) = Regular.edge e by rfl,link]
  exact Awning.link_box big

theorem center_eq (big : 40000 ≤ L) (S : TileTime.Stations L sense) (D : Design Q s)
    (e : Rail u h Q) (a : ℕ → Turn) (d : ℕ) (b j : Bool) :
    face D big S (Rail.face e) = layer D sense L e d a b j (d+3) := by
  rw [Awning.layer,Awning.spine big,face,← link big S]
  rfl

theorem hub (D : Design Q s) (big : 40000 ≤ L) (S : TileTime.Stations L sense)
    (g : Block.cell v = Regular.socket e b) :
    convexHull ℝ (face D big S (Rail.face e)) ∩ convexHull ℝ (face D big S (Block.face u h v)) =
      {carry D (Rail.face e) (read u (Rail.tip e b))} := by
  rw [face,face,Awning.carries_same D g]
  apply StrictTree.move_inter (Awning.rigid D _)
  change convexHull ℝ (marks big S (Regular.edge e)) ∩ convexHull ℝ (marks big S (Regular.cell h v)) = _
  rw [link,Awning.end_eq sense big e b]
  exact Awning.exact_contact (by exact_mod_cast big) (roof big S (Awning.paired g) (Regular.active e))

theorem socket (big : 40000 ≤ L) (S : TileTime.Stations L sense)
    (ok : Allowed d L a δ) (g : Block.cell v = Regular.socket e b') (m : l ≤ d+2) :
    Disjoint (convexHull ℝ (layer D sense L e d a b j l)) (convexHull ℝ (face D big S (Block.face u h v))) := by
  rw [Awning.layer,face,Awning.carries_same D g,Awning.retarget big b']
  apply Awning.carries
  have near : Retreat.near δ Ten.Opening.straight :=
    ⟨by norm_num [Ten.Opening.straight],by simpa [Ten.Opening.straight] using ok.pos⟩
  have l := (Awning.opened ok.big (roof big S (Awning.paired g) (Regular.active e)) ok near).2
    (b' ^^ b) j l m
  have tr : Ten.Opening.straight.act = id := by funext x; ext <;> simp [Turn.act,Ten.Opening.straight]
  simp only [tr,Set.image_id] at l
  rw [Awning.restore (Fabric.factor_pos ok.big)] at l
  exact l

theorem mixed (small : Bounded D (1/100)) (e : Rail u h Q)
    (x : Block.cell v ≠ Rail.start e) (y : Block.cell v ≠ Rail.stop e) :
    Far (face D big S (Block.face u h v)) (face D big S (Rail.face e)) :=
  fun _ _ h₁ h₂ => (tile_bound small _).gap (rail_bound small _)
    (le_trans (by norm_num) (Distance.mixed_spacing (Rail.adj e) x y)) h₁ h₂

theorem remote (small : Bounded D (1/100)) (ok : Allowed d L a δ)
    (len : Awning.Short d L) (m : l ≤ d+2) :
    Disjoint (convexHull ℝ (layer D sense L e d a b j l))
      (convexHull ℝ (face D big S (Block.face u h v))) := by
  by_cases x : Block.cell v = Rail.start e
  · exact socket big S ok (b':=false) x m
  by_cases y : Block.cell v = Rail.stop e
  · exact socket big S ok (b':=true) y m
  have g : Far (face D big S (Block.face u h v)) (layer D sense L e d a b j l) :=
    fun _ _ h₁ h₂ => (tile_bound small _).gap
      (Awning.layer_bound small ok.toDecorated len (show l ≤ d+3 by omega))
      (le_trans (by norm_num) (Distance.mixed_spacing (Rail.adj e) x y)) h₁ h₂
  exact g.disjoint.symm

end VertexDecision.Universal.Canopy
