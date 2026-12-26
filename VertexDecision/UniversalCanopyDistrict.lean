import VertexDecision.UniversalCanopyApproach
import VertexDecision.UniversalWideReach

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

theorem cross_edge :
    (route u h Q).board.adj (.inl p) (.inr z) ↔ ∃ t : LeadsOf u h Q, p = Wire.tail t ∧ endpiece t = z := by
  constructor
  · rintro ⟨q,hq,eq⟩
    rcases List.mem_append.mp hq with a|a
    · rcases List.mem_append.mp a with b|b <;> obtain ⟨w,_,rfl⟩ := List.mem_map.mp b
      · rcases eq with ⟨_,e⟩|⟨e,_⟩ <;> cases e
      rcases eq with ⟨e,_⟩|⟨_,e⟩ <;> cases e
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp a
    rcases eq with ⟨a,b⟩|⟨a,_⟩
    · exact ⟨t,(Sum.inl.inj a).symm,Sum.inr.inj b⟩
    cases a
  rintro ⟨t,rfl,rfl⟩
  exact ⟨_,Fabric.Wide.terminal t,.inl ⟨rfl,rfl⟩⟩

theorem connected (g : District.Window E h large big (endpiece t) A) :
    convexHull ℝ (face E big (stations h Q large big) (Wire.tail t)) ∩ convexHull ℝ A =
      {(position E big (stations h Q large big) (Wire.tail t)).view
        (Fabric.Wide.origin big (stations h Q large big) (.inl (Wire.tail t)) ((route u h Q).site t))} := by
  have hA := ((g.entrance t rfl).elim And.right (fun k => (k.1 rfl).elim))
  rw [pin_at,hA,add_comm]
  have eq : Distance.owner (Wire.tail t) = Lattice.owner t := Wire.owns t
  rw [eq]
  change convexHull ℝ (face E big _ (Rail.face (Awning.last t))) ∩ _ = _
  rw [center_eq big (stations h Q large big) E (Awning.last t) Ten.Opening.zero 0 false false,
    tail_eq]
  exact Awning.connection large big t

theorem near_device (g : District.Window E h large big z A) (tr : Routed E M)
    (ok : Allowed d L a δ) (len : Awning.Short d L) (p : Frame u h Q) :
    (convexHull ℝ (face E big (stations h Q large big) p) ∩ convexHull ℝ A).Nonempty ↔
      (route u h Q).board.adj (.inl p) (.inr z) := by
  rw [cross_edge]
  constructor
  · intro meet
    rcases Distance.frame_cases p with ⟨v,rfl⟩|⟨e,rfl⟩
    · obtain ⟨x,u,v'⟩ := meet
      exact (Set.disjoint_left.mp (block_clear g tr v) u v').elim
    rw [center_eq big (stations h Q large big) E e a d false false,touches g tr ok len le_rfl] at meet
    obtain ⟨_,t,rfl,y⟩ := meet
    exact ⟨t,rfl,y⟩
  rintro ⟨t,rfl,rfl⟩
  rw [connected g]
  exact Set.singleton_nonempty _

theorem no_device (g : District.Window E h large big z A) (tr : Routed E M)
    (ok : Allowed d L a δ) (len : Awning.Short d L)
    (diff : ¬(route u h Q).board.adj (.inl p) (.inr z)) :
    Disjoint (convexHull ℝ (face E big (stations h Q large big) p)) (convexHull ℝ A) :=
  Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp fun n =>
    diff ((near_device g tr ok len p).mp n))

theorem passive (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (f : Decor.active (.inr z : Sheet u h Q) = false) :
    let T := (Beam.panel h Q large big).rest (.inr z) f
    let Y := Fabric.Wide.part big (stations h Q large big) (.inr z)
    Y.rim = T.rim ∧ Y.origin = T.origin := by
  intro T Y
  have e : ¬ Decor.active (.inr z : Sheet u h Q) = true := Bool.eq_false_iff.mp f
  simp only [Y,Fabric.Wide.part,Fabric.Wide.sheet,dite_eq_right e,Fabric.Wide.panel]
  exact ⟨rfl,rfl⟩

variable {c : Address Q} {g : Device.supported c}
    {Z : StationPart c → Pose} {V : StationPart c → V2}

theorem actual (P : District.Plan E h large big g Z V) (j : StationPart c) :
    let S := stations h Q large big
    let Y := District.poseAt h large big g Z j
    let i : Sheet u h Q := .inr ⟨c,j⟩
    let R := (Fabric.Wide.part big S i).rim
    PhysicalHinge.Direct Y ∧ Y.view '' Lock.Plate.corners R = District.fieldSet h large big g Z j ∧
    District.Window E h large big ⟨c,j⟩ (Y.view '' Lock.Plate.corners R) ∧
    ∀ x, Y.view (Fabric.Wide.origin big S i x) = (Z j).view (read u x) := by
  have v := passive (z:=⟨c,j⟩) large big (h:=h) (Device.passive g h j)
  dsimp only
  simp only [v.1,Fabric.Wide.origin,v.2]
  exact P.placed _

theorem docked (P : District.Plan E h large big g Z V) (r : Lattice.Leads u h c) :
    let t : LeadsOf u h Q := ⟨c,r⟩
    let S := stations h Q large big
    let X := position E big S (Wire.tail t)
    let Y := District.poseAt h large big g Z (endpiece t).2
    let x := (route u h Q).site t
    let R := (Fabric.Wide.part big S (.inr (endpiece t))).rim
    let mark := X.view (Fabric.Wide.origin big S (.inl (Wire.tail t)) x)
    Y.view (Fabric.Wide.origin big S (.inr (endpiece t)) x) = mark ∧
    convexHull ℝ (face E big S (Wire.tail t)) ∩ convexHull ℝ (Y.view '' Lock.Plate.corners R) =
      {mark} := by
  intro t S X Y x R mark
  have w := actual P (endpiece t).2
  refine ⟨?_,connected w.2.2.1⟩
  have eq : Distance.owner (Wire.tail t) = Lattice.owner t := Wire.owns t
  refine (w.2.2.2 x).trans ((P.entry r (read u x)).trans ?_)
  dsimp only [mark,X]
  rw [pin_at,eq,add_comm]

end VertexDecision.Universal.Canopy
