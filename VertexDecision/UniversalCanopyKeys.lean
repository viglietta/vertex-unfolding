import VertexDecision.UniversalCanopyDistrict
import VertexDecision.UniversalImprintBase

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

def core (D : Design Q s) (big : 40000 ≤ L) (S : TileTime.Stations L sense) (p : Frame u h Q) :=
  (position D big S p).view '' Lock.Plate.corners (Fabric.Wide.part big S (.inl p)).rim

def hit (D : Design Q s) (big : 40000 ≤ L) (S : TileTime.Stations L sense)
    (p : Frame u h Q) (x : XY) :=
  (position D big S p).view (Fabric.Wide.origin big S (.inl p) x)

def extra (D : Design Q s) (big : 40000 ≤ L) (S : TileTime.Stations L sense)
    (p : Frame u h Q) (g : Decor.active (.inl p) = true) (x : XY)
    (d : ℕ) (a : ℕ → Turn) (j : Bool) (l : ℕ) :=
  (position D big S p).view ''
    (embed (((Fabric.connectors h Q).part (.inl p) g).axes (sense (.inl p)) x)
      (Fabric.Wide.origin big S (.inl p) x) (Fabric.factor L) '' Ten.Opening.copy d L a false j l)

def Key (p : Frame u h Q) (x : XY) :=
  (Sum.inl p,x) ∈ Exclusive.slots (route u h Q).board.pins

theorem locate {p : Frame u h Q} (g : Decor.active (.inl p) = true) (k : Key p x) :
    ∃ (e : Rail u h Q) (b : Bool), p = Rail.face e ∧ x = Rail.tip e b := by
  rcases Distance.frame_cases p with ⟨v,rfl⟩|⟨e,rfl⟩
  · exact (Bool.false_ne_true ((Regular.passive h v).symm.trans g)).elim
  have t := Fabric.picked_slot g k
  change x ∈ (Wire.points u h Q (.inl (Rail.face e))).take 2 at t
  rw [Rail.stock] at t
  simp [Trunk.link] at t
  rcases t with z|z
  · exact ⟨e,false,rfl,z⟩
  exact ⟨e,true,rfl,z⟩

theorem hit_eq (p : Frame u h Q) (x : XY) :
    hit D big S p x = D.pos (Distance.owner p) + read u x := pin_at _ _ _ _ _

theorem core_eq (p : Frame u h Q) : core D big S p = face D big S p := placed _ _ _ _

theorem extra_eq (e : Rail u h Q) (b : Bool) :
    extra D big S (Rail.face e) (Regular.active e) (Rail.tip e b) d a j l =
      layer D sense L e d a b j l := by
  rw [Awning.layer,Awning.retarget big b,Bool.xor_self]
  simp only [extra,Set.image_image]
  apply Set.image_congr
  intro z _
  rw [position,PhysicalHinge.shift_view]
  simp only [Awning.carry,Awning.view,Awning.chart,Fabric.Wide.origin,embed,atCorner,Lattice.read,Regular.edge]
  abel

theorem fixed {g : Decor.active (.inl p) = true} (k : Key p x) :
    extra D big S p g x d a j (d+3) = core D big S p := by
  obtain ⟨e,b,rfl,rfl⟩ := locate g k
  erw [extra_eq,core_eq,center_eq big S D e a d b j]

theorem apart (small : Bounded D (1/100)) (ok : Allowed d L a δ) (len : Awning.Short d L)
    {g : Decor.active (.inl p) = true} (k : Key p x) (m : l ≤ d+2) (ne : p ≠ q) :
    Disjoint (convexHull ℝ (extra D big S p g x d a j l)) (convexHull ℝ (core D big S q)) := by
  obtain ⟨e,b,rfl,rfl⟩ := locate g k
  erw [extra_eq,core_eq]
  let r : Row u h Q d := (e,b,j,⟨l,by omega⟩)
  exact uncapped (r:=r) small ok len (fun h => ne h.1)

theorem cross (small : Bounded D (1/100)) (ok : Decorated d L a) (len : Awning.Short d L)
    {g : Decor.active (.inl p) = true} {g' : Decor.active (.inl q) = true}
    (k : Key p x) (k' : Key q y) (ne : (p,x) ≠ (q,y)) (m : l ≤ d+2) (m' : l' ≤ d+2) :
    Disjoint (convexHull ℝ (extra D big S p g x d a j l))
      (convexHull ℝ (extra D big S q g' y d a j' l')) := by
  obtain ⟨e,b,rfl,rfl⟩ := locate g k
  obtain ⟨f,b',rfl,rfl⟩ := locate g' k'
  erw [extra_eq,extra_eq]
  by_cases eq : e = f
  · subst f
    exact Awning.different ok m m' (.inl fun s => ne (by rw [s]))
  exact (Awning.rails small ok ok len (by omega) (by omega) eq).disjoint

theorem avoids (w : District.Window E h large big z A) (tr : Routed E M)
    (ok : Allowed d L a δ) (len : Awning.Short d L)
    {g : Decor.active (.inl p) = true} (k : Key p x) (m : l ≤ d+2) :
    Disjoint (convexHull ℝ (extra E big (stations h Q large big) p g x d a j l)) (convexHull ℝ A) := by
  obtain ⟨e,b,rfl,rfl⟩ := locate g k
  erw [extra_eq]
  exact strip_clear w tr ok len (e,b,j,⟨l,by omega⟩)

end VertexDecision.Universal.Canopy
