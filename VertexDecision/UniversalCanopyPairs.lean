import VertexDecision.UniversalCanopyPins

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

def Meets (D : Design Q s) (big : 40000 ≤ L) (S : TileTime.Stations L sense)
    (p q : Frame u h Q) (x : XY) :=
  FramePin p q x ∧ convexHull ℝ (face D big S p) ∩ convexHull ℝ (face D big S q) =
    {D.pos (Distance.owner p) + read u x}

theorem Meets.symm (b : Meets D big S p q x) : Meets D big S q p x :=
  ⟨b.1.symm,by rw [Set.inter_comm,b.2,b.1.owners]⟩

theorem contacts (small : Bounded D (1/100)) (v : Distance.Block Q) (e : Rail u h Q) :
    Far (face D big S (Block.face u h v)) (face D big S (Rail.face e)) ∨
    ∃ x, Meets D big S (Block.face u h v) (Rail.face e) x := by
  have touch (b : Bool) (a : Block.cell v = Regular.socket e b) :
      Meets D big S (Block.face u h v) (Rail.face e) (Rail.tip e b) := by
    refine ⟨Awning.frame_pin a,?_⟩
    rw [Set.inter_comm,hub D big S a,Awning.carry,(Awning.frame_pin a).owners,add_comm]
  by_cases x : Block.cell v = Rail.start e
  · exact .inr ⟨_,touch false x⟩
  by_cases y : Block.cell v = Rail.stop e
  · exact .inr ⟨_,touch true y⟩
  exact .inl (mixed small e x y)

theorem pairs (small : Bounded D (1/100)) (ne : p ≠ q) :
    Far (face D big S p) (face D big S q) ∨ ∃ x, Meets D big S p q x := by
  rcases Distance.frame_cases p with ⟨v,rfl⟩|⟨e,rfl⟩ <;>
    rcases Distance.frame_cases q with ⟨w,rfl⟩|⟨f,rfl⟩
  · have g : Block.cell v ≠ Block.cell w := fun k => ne (congrArg _ (Block.injective k))
    exact .inl fun _ _ h₁ h₂ => (tile_bound small _).gap (tile_bound small _)
      (le_trans (by norm_num) (Distance.tile_spacing g)) h₁ h₂
  · exact contacts small v f
  · rcases contacts (S:=S) (big:=big) small w e with j|⟨x,j⟩
    · exact .inl fun _ _ v' w' => (j w' v').trans_eq (dist_comm _ _)
    exact .inr ⟨x,j.symm⟩
  exact .inl fun _ _ h₁ h₂ => (rail_bound small _).gap (rail_bound small _)
    (le_trans (by norm_num) (Distance.rail_spacing (fun k => ne (congrArg Rail.face (Rail.middle k))))) h₁ h₂

theorem retained (D : Design Q s) (big : 40000 ≤ L) (S : TileTime.Stations L sense)
    (g : FramePin p q x) : D.pos (Distance.owner p) + read u x ∈ face D big S p := by
  have k : (.inl p,x) ∈ Exclusive.slots (route u h Q).board.pins := by
    rcases g with t|t
    · exact Exclusive.slot_iff.mpr ⟨_,(route u h Q).old.pins _ t,.inl rfl⟩
    exact Exclusive.slot_iff.mpr ⟨_,(route u h Q).old.pins _ t,.inr rfl⟩
  rw [← placed,← pin_at D big S p x]
  exact Set.mem_image_of_mem _ ((Fabric.Wide.part big S (.inl p)).prior x k)

theorem pinned (small : Bounded D (1/100)) (g : FramePin p q x) : Meets D big S p q x := by
  have ne : p ≠ q := by
    rcases g with g|g
    · exact Outlet.no_loop _ g
    exact Ne.symm (Outlet.no_loop _ g)
  have m : D.pos (Distance.owner p) + read u x ∈
      convexHull ℝ (face D big S p) ∩ convexHull ℝ (face D big S q) :=
    ⟨subset_convexHull ℝ _ (retained D big S g),
      by rw [g.owners]; exact subset_convexHull ℝ _ (retained D big S g.symm)⟩
  rcases pairs (S:=S) (big:=big) small ne with a|⟨_,a⟩
  · exact (Set.disjoint_left.mp a.disjoint m.1 m.2).elim
  rw [a.2,Set.mem_singleton_iff] at m
  exact ⟨g,by rw [a.2,m]⟩

theorem unpinned (small : Bounded D (1/100)) (ne : p ≠ q)
    (g : ¬ (route u h Q).board.adj (.inl p) (.inl q)) :
    Far (face D big S p) (face D big S q) :=
  (pairs small ne).resolve_right fun ⟨_,a⟩ => g a.1.edge

theorem graph (D : Design Q s) (big : 40000 ≤ L) (S : TileTime.Stations L sense)
    (small : Bounded D (1/100)) (ne : p ≠ q) :
    (convexHull ℝ (face D big S p) ∩ convexHull ℝ (face D big S q)).Nonempty ↔
      (route u h Q).board.adj (.inl p) (.inl q) := by
  constructor
  · rintro ⟨_,g,w⟩
    by_contra n
    exact Set.disjoint_left.mp (unpinned small ne n).disjoint g w
  intro a
  obtain ⟨_,m⟩ := Distance.frame_adj.mp a
  rw [(pinned (S:=S) (big:=big) small m).2]
  exact Set.singleton_nonempty _

end VertexDecision.Universal.Canopy
