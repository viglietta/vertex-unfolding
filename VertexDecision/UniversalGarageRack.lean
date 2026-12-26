import VertexDecision.UniversalGarageFace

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

def tile (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (j : Job Q) (up : Bool) (i : Node) (p : Decor.short i = false) :=
  (Beam.panel h Q large big).rest (j.tile h up i) p

theorem tile_eq (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (j : Job Q) (up : Bool) (p : Decor.short i = false) :
    tile h large big j up i p = (Beam.socket (h:=h) large big j (.rack up i) p).val := by
  have v : ¬ Device.supported j.name := by
    change ¬ (Trace.Build.Device.bar j.long = .hinge ∨ ∃ k, Trace.Build.Device.bar j.long = .check k)
    simp
  change (Beam.partAt (h:=h) large big ⟨j.name,.rack up i⟩ p).val = _
  unfold Beam.partAt
  simp only [v,↓reduceDIte]
  rfl

theorem regular_tile (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (j : Job Q) (up : Bool) (p : Decor.short i = false) (q : ¬front i) :
    Awning.RoofAt Beam.finalSense L (j.tile h up i) (tile h large big j up i p) ∧
      Box (axis j u up i) ((size i:ℝ)/10000000) (Awning.corners (tile h large big j up i p)) := by
  have v : ((size i:ℝ)/10000000) = 7/8 := by norm_num [size,p]
  rw [tile_eq,v]
  obtain ⟨x,y⟩ := not_or.mp q
  by_cases k : i = .fork
  · subst i
    let flip := !Beam.finalSense (j.tile h up .inlet)
    have e : (Beam.socket (h:=h) large big j (.rack up .fork) p).val =
        j.fork h big up flip := by simp [Beam.socket]; rfl
    rw [e,← fork_axis j u up flip]
    exact ⟨Awning.rack_fork j big (Beam.ready j).1 up,Awning.rack_fork_box j big up flip⟩
  have t := (Brace.Job.kind p (by rintro (_|_) <;> assumption)).resolve_right k
  have e : (Beam.socket (h:=h) large big j (.rack up i) p).val =
      j.regular h big Beam.finalSense up t := by
    simp only [Beam.socket,x,y,k,↓reduceDIte]
    rfl
  rw [e,axis,dock,p,ite_eq_right Bool.false_ne_true]
  exact ⟨Awning.rack_roof j big _ up t,Awning.rack_box j big _ up t⟩

theorem shelter (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (j : Job Q) (up : Bool) (p : Decor.short i = false) :
    Awning.RoofAt Beam.finalSense L (j.tile h up i) (tile h large big j up i p) := by
  by_cases q : front i
  · rcases q with rfl|rfl
    · exact jaw_roof h large big j up false
    exact jaw_roof h large big j up true
  exact (regular_tile h large big j up p q).1

def hub (h : 0 < u) (L : ℚ) (j : Job Q) (up : Bool) (i : Node) (p : Decor.short i = true) :=
  Awning.link ((Fabric.connectors h Q).part (j.tile h up i) p)
    (Beam.finalSense (j.tile h up i)) L

def layer (h : 0 < u) (L : ℚ) (j : Job Q) (up : Bool) (i : Node) (p : Decor.short i = true)
    (N : ℕ) (a : ℕ → Turn) (b f : Bool) (w : ℕ) :=
  Awning.chart Beam.finalSense L (j.tile h up i) p (j.pin u up i) '' Ten.Opening.copy N L a b f w

inductive Rack (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (up : Bool) (i : Node) : Bool → Set V2 → Prop
  | passive (p : Decor.short i = false) : Rack h large big D j up i true
      (Measure.addAt (Drive.offset D j up) (Awning.corners (tile h large big j up i p)))
  | spine (p : Decor.short i = true) : Rack h large big D j up i true
      (Measure.addAt (Drive.offset D j up) (hub h L j up i p))
  | row (p : Decor.short i = true) {N : ℕ} {a : ℕ → Turn} {δ : ℝ}
      (ok : Allowed N L a δ) (len : Awning.Short N L) (b f : Bool) (w : ℕ)
      (hw : w ≤ N+2) : Rack h large big D j up i false
      (Measure.addAt (Drive.offset D j up) (layer h L j up i p N a b f w))

theorem seam (h : 0 < u) (j : Job Q) (up : Bool) (v : i ≠ .stem) :
    Wire.contact (j.tile h up (Bar.parent i)) (j.tile h up i) (j.pin u up i) ∈
      (route u h Q).board.pins :=
  Measure.pack j (SocketBlock.list_seam (j.mark u h) (j.pos u) up i v)

theorem active_pin (h : 0 < u) (j : Job Q) (up : Bool) (p : Decor.short i = true) :
    j.pin u up i ∈ ((route u h Q).board.corners (j.tile h up i)).take 2 :=
  Awning.primary (i:=j.tile h up (Bar.parent i))
    (.inl (seam h j up (by rintro rfl; contradiction))) p

theorem Rack.inside (r : Rack h large big D j up i k A) (m : x ∈ convexHull ℝ A) :
    Inside (frame up i) (center D j up) x := by
  have active (p : Decor.short i = true) : ¬front i := by
    rintro (rfl|rfl) <;> contradiction
  have extent (p : Decor.short i = true) : ((size i:ℝ)/10000000) = 9/40 := by
    norm_num [size,p]
  cases r with
  | passive p =>
    by_cases q : front i
    · rcases q with rfl|rfl
      · erw [jaw_panel h large big D j up false] at m
        exact jaw_inside (Device.range large big) m
      erw [jaw_panel h large big D j up true] at m
      exact jaw_inside (Device.range large big) m
    exact center_extent q (regular_tile h large big j up p q).2 m
  | spine p =>
    refine center_extent (active p) ?_ m
    rw [extent p,← short_axis h j up p]
    exact Awning.packet_bound big h (active_pin h j up p)
  | row p ok len b f w hw =>
    refine center_extent (active p) ?_ m
    rw [extent p,← short_axis h j up p]
    exact Awning.row_bound ok.toDecorated len h (active_pin h j up p) hw

end VertexDecision.Universal.Garage

