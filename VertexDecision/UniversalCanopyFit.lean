import VertexDecision.UniversalCanopySupport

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


open VertexDecision.Universal.Lattice (endpiece Address LeadsOf StationPart)
open TileTime (stations preset)
variable {E : Design Q (rate u)} {z : Lattice.Parts Q} {t : LeadsOf u h Q}

open Printing (Hook pinAt)
variable {W : Sheet u h Q → V2 → V2}

abbrev panel (large : 10^9 ≤ u) (big : 40000 ≤ L) (W : Sheet u h Q → V2 → V2) :=
  Printing.face big (stations h Q large big) W

abbrev port (large : 10^9 ≤ u) (big : 40000 ≤ L) (W : Sheet u h Q → V2 → V2) :=
  pinAt big (stations h Q large big) W

abbrev outside (large : 10^9 ≤ u) (big : 40000 ≤ L) (W : Sheet u h Q → V2 → V2)
    (d : ℕ) (a : ℕ → Turn) (i : Sheet u h Q) (x : XY) (g : Hook i x) :=
  Printing.row big (stations h Q large big) W d a i g.live x

structure Inside (E : Design Q (rate u)) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (W : Sheet u h Q → V2 → V2) : Prop where
  rigid : ∀ i x y, sq2 (W (.inr i) x - W (.inr i) y) = sq2 (x-y)
  direct : ∀ i x y z, Cell.turn (W (.inr i) x) (W (.inr i) y) (W (.inr i) z) = Cell.turn x y z
  windows : ∀ i, District.Window E h large big i (panel large big W (.inr i))
  ports : ∀ t : LeadsOf u h Q, port large big W (.inr (endpiece t)) ((route u h Q).site t) =
    E.pos (Lattice.owner t) + read u ((route u h Q).site t)
  rack : ∀ (r : Brace.Job Q) (up : Bool) i, i ≠ Bar.Node.stem →
    port large big W (r.tile h up i) (r.pin u up i) = Drive.mark E r up i
  joint : ∀ q ∈ (Lattice.layoutData u h Q).pins,
    port large big W (.inr q.src) q.left = port large big W (.inr q.dst) q.right ∧
    convexHull ℝ (panel large big W (.inr q.src)) ∩ convexHull ℝ (panel large big W (.inr q.dst)) =
      {port large big W (.inr q.src) q.left}
  clear : ∀ i j, i ≠ j → ¬(route u h Q).board.adj (.inr i) (.inr j) →
    Imprint.clears (panel large big W (.inr i)) (panel large big W (.inr j))
      (Drive.phaseAt h E (.inr i)) (Drive.phaseAt h E (.inr j))

structure LocalRows (E : Design Q (rate u)) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (W : Sheet u h Q → V2 → V2) (d : ℕ) (a : ℕ → Turn) : Prop where
  windows : ∀ i x (g : Hook (.inr i) x) j k, k ≤ d+2 →
    District.Window E h large big i (outside large big W d a (.inr i) x g j k)
  spine : ∀ i x (g : Hook (.inr i) x) j,
    outside large big W d a (.inr i) x g j (d+3) = panel large big W (.inr i)
  far : ∀ i x (g : Hook (.inr i) x) j k, k ≤ d+2 → ∀ v, i ≠ v →
    Disjoint (convexHull ℝ (outside large big W d a (.inr i) x g j k))
      (convexHull ℝ (panel large big W (.inr v)))
  pair : ∀ i x (g : Hook (.inr i) x) v y (g' : Hook (.inr v) y), (i,x) ≠ (v,y) → ∀ j b k r,
    k ≤ d+2 → r ≤ d+2 →
    Disjoint (convexHull ℝ (outside large big W d a (.inr i) x g j k))
      (convexHull ℝ (outside large big W d a (.inr v) y g' b r))

theorem Framed.pins (m : Framed E big (stations h Q large big) W)
    (small : Bounded E (1/100)) (v : Inside E large big W) (q : Pin (Sheet u h Q))
    (k : q ∈ (route u h Q).board.pins) :
    port large big W q.src q.left = port large big W q.dst q.right ∧
    convexHull ℝ (panel large big W q.src) ∩ convexHull ℝ (panel large big W q.dst) =
      {port large big W q.src q.left} := by
  rcases List.mem_append.mp k with k|k
  · rcases List.mem_append.mp k with k|k <;> obtain ⟨r,e,rfl⟩ := List.mem_map.mp k
    · exact m.joint small r e
    exact v.joint r e
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp k
  exact ⟨(m.jack t).trans (v.ports t).symm,m.enters (v.windows (endpiece t))⟩

theorem Framed.main (m : Framed E big (stations h Q large big) W)
    (tr : Routed E M) (ok : Allowed d L a δ) (len : Awning.Short d L) (v : Inside E large big W) :
    Printing.Main big (stations h Q large big) E W := by
  refine ⟨?_,?_,⟨fun r _ => m.plug _ _,v.ports,v.rack⟩,fun q k => (m.pins tr.small v q k).1,
    fun q k => (m.pins tr.small v q k).2,?_⟩
  · rintro (i|i)
    · exact m.rigid i
    exact v.rigid i
  · rintro (i|i)
    · exact m.direct i
    exact v.direct i
  rintro (i|i) (j|j) ne gap
  · exact m.clear tr.small ne gap _ _
  · exact m.elsewhere tr ok len (v.windows j) ((List.finite_toSet _).image _) gap _ _
  · exact (m.elsewhere tr ok len (v.windows i) ((List.finite_toSet _).image _) (p:=j)
      (fun ⟨q,z,r⟩ => gap ⟨q,z,r.symm⟩) _ _).swap
  exact v.clear i j (fun h => ne (congrArg _ h)) gap

theorem Framed.outliers (m : Framed E big (stations h Q large big) W)
    (tr : Routed E M) (ok : Allowed d L a δ) (len : Awning.Short d L)
    (v : ∀ i, District.Window E h large big i (panel large big W (.inr i)))
    (u' : LocalRows E large big W d a) :
    Printing.Outliers big (stations h Q large big) W d a := by
  constructor
  · rintro (i|i) x g j
    · exact m.spine g
    exact u'.spine i x g j
  · rintro (i|i) x g j k hk (r|r) ne
    · exact m.far tr.small ok len g hk ne
    · exact m.window tr ok len g hk (v r)
    · exact (m.side tr ok len (u'.windows i x g j k hk) g.live).symm
    exact u'.far i x g j k hk r (fun h => ne (congrArg _ h))
  rintro (i|i) x g (r|r) y g' ne j b k l hk hl
  · exact m.pair tr.small ok.toDecorated len g g' ne hk hl
  · exact m.window tr ok len g hk (u'.windows r y g' b l hl)
  · exact (m.window tr ok len g' hl (u'.windows i x g j k hk)).symm
  exact u'.pair i x g r y g' (fun t => ne (by obtain ⟨rfl,rfl⟩ := Prod.mk.inj t; rfl)) j b k l hk hl

end VertexDecision.Universal.Canopy
