import VertexDecision.UniversalGarageAlign
import VertexDecision.UniversalImprintBase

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

open Measure (Part addAt startAt liftAt piece rims common)
open Lock.Plate (hand)
variable {p q : Piece}

open TileTime (stations preset)
open Fabric.Wide (part origin)
open PhysicalHinge (shift shift_view Direct turn)
variable {v : Turn}

open Filter _root_.Topology

theorem Clear.eventual {s t : Stage} (e : Clear s t A B) (l : A.Finite) (r : B.Finite) :
    Imprint.clears A B s t := by
  rcases e with z|⟨v,w,p,q,z⟩
  · exact Imprint.unchanged l r z
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have x := z.opened (show 0 < t from ht)
  simpa only [UniversalWrite.shifted,funext (p.motion t),funext (q.motion t)] using x

theorem releases (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q)
    (e : v.act (Supply.Bank.input u j.long) = liftAt D j)
    (ne : p ≠ q) (z : ¬(board h j).adj p q) :
    Imprint.clears (marks h large big D j v p) (marks h large big D j v q)
      (Drive.drive h D j p) (Drive.drive h D j q) := by
  have g := equipment h large big D j e
  exact ((g p).clear (g q) ne (fun _ _ => z)).eventual
    ((List.finite_toSet _).image _) ((List.finite_toSet _).image _)

theorem Rack.active (s : Rack h large big D j up i false A) :
    Decor.short i = true := by cases s; assumption

theorem Rack.ordinary (s : Rack h large big D j up i false A) : ¬front i := by
  have g := s.active
  rintro (rfl|rfl) <;> contradiction

theorem Rack.apart (s : Rack h large big D j up i false A)
    (t : Equipment h large big D j q f B) (ne : Piece.rack up i ≠ q) :
    Disjoint (convexHull ℝ A) (convexHull ℝ B) := by
  cases t with
  | @rack side r f B g =>
    by_cases z : side = up
    · subst side
      apply Set.disjoint_left.mpr
      intro x l r'
      have d : i ≠ r := fun m => ne (by rw [m])
      have p := (s.touch (x:=x) g d (fun v => s.ordinary v.1)).mp ⟨l,r'⟩
      exact Bool.false_ne_true p.1
    obtain rfl : side = !up := by cases up <;> cases side <;> first | rfl | contradiction
    exact s.opposite g
  | stick =>
    exact Set.disjoint_left.mpr fun _ e v => (narrow_stick h large v).excludes s.ordinary (s.inside e)
  | cap =>
    exact Set.disjoint_left.mpr fun _ e v => (narrow_cap h large big v).excludes s.ordinary (s.inside e)

def strip (h : 0 < u) (L : ℚ) (D : Design Q (rate u)) (j : Job Q) (up : Bool)
    (i : Node) (e : Decor.short i = true) (z : XY) (N : ℕ) (a : ℕ → Turn) (f : Bool) (w : ℕ) :=
  addAt (Drive.offset D j up)
    (Awning.chart Beam.finalSense L (j.tile h up i) e z '' Ten.Opening.copy N L a false f w)

def SlotAt (h : 0 < u) (j : Job Q) (up : Bool) (i : Node) (z : XY) :=
  z ∈ ((route u h Q).board.corners (j.tile h up i)).take 2

variable {z y' : XY} {w' : ℕ} {e : Decor.short i = true}

theorem strip_layer (h : 0 < u) (big : 40000 ≤ L) (D : Design Q (rate u)) (j : Job Q)
    (up : Bool) (e : Decor.short i = true) (m : SlotAt h j up i z)
    (N : ℕ) (a : ℕ → Turn) (f : Bool) (w : ℕ) :
    let P := (Fabric.connectors h Q).part (j.tile h up i) e
    strip h L D j up i e z N a f w = addAt (Drive.offset D j up)
      (layer h L j up i e N a (P.far (j.pin u up i) ^^ P.far z ^^ false) f w) := by
  intro P
  exact congrArg (addAt (Drive.offset D j up))
    (Awning.row_eq (P:=P) big h m (active_pin h j up e))

theorem strip_rack (large : 10^9 ≤ u) (big : 40000 ≤ L) (D : Design Q (rate u))
    (j : Job Q) (up : Bool) (e : Decor.short i = true) (m : SlotAt h j up i z)
    (ok : Allowed N L a δ) (len : Awning.Short N L) (f : Bool) (hw : w ≤ N+2) :
    Rack h large big D j up i false (strip h L D j up i e z N a f w) := by
  rw [strip_layer h big D j up e m]
  exact .row e ok len _ _ _ hw

theorem strip_end (large : 10^9 ≤ u) (big : 40000 ≤ L) (D : Design Q (rate u))
    (j : Job Q) (v : Turn) (up : Bool) (e : Decor.short i = true) (m : SlotAt h j up i z)
    (N : ℕ) (a : ℕ → Turn) (f : Bool) :
    strip h L D j up i e z N a f (N+3) = marks h large big D j v (.rack up i) := by
  rw [rack_marks,active_marks h large big j up e,strip,Ten.Opening.copy,Ten.Opening.center_eq,
    Ten.Opening.side_center,hub,Awning.port _ _ big h m]
  rfl

theorem different (ok : Allowed N L a δ) (D : Design Q (rate u))
    (e : Decor.short i = true) (l : SlotAt h j up i z) (r : SlotAt h j up i y') (ne : z ≠ y')
    (m : w ≤ N+2) (m' : w' ≤ N+2) (b f : Bool) :
    Disjoint (convexHull ℝ (strip h L D j up i e z N a b w))
      (convexHull ℝ (strip h L D j up i e y' N a f w')) := by
  let P := (Fabric.connectors h Q).part (j.tile h up i) e
  have p : P.far z ≠ P.far y' := by
    intro c
    exact ne ((P.end_at l).trans (by rw [c]; exact (P.end_at r).symm))
  have q : (P.far (j.pin u up i) ^^ P.far z ^^ false) ≠
      (P.far (j.pin u up i) ^^ P.far y' ^^ false) := by
    simp only [Bool.xor_false]
    exact fun t => p (Bool.xor_right_inj.mp t)
  have big : 40000 ≤ L := by exact_mod_cast ok.big
  rw [strip_layer h big D j up e l,strip_layer h big D j up e r]
  unfold addAt
  rw [StrictTree.move_hull (f:=(Drive.offset D j up + ·)) (by intro x y; simp),
    StrictTree.move_hull (f:=(Drive.offset D j up + ·)) (by intro x y; simp)]
  apply Set.disjoint_image_of_injective (add_right_injective _)
  exact Awning.clear (Fabric.factor_pos ok.big) _ _ (ok.other_row m m' (.inl q))

end VertexDecision.Universal.Garage

