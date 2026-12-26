import VertexDecision.UniversalRoofFoot

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Flare Outline DiskSection Branches Cap.Links
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000
set_option Elab.async false
set_option maxRecDepth 4096

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore) [plan : JointPlan c]
local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Wire" => SurfaceE A.WallIndex c.sel
local notation "Cut" => splitEdge A.sideLabel c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "Peg" => c.shortPin plan.chart
local notation "Core" => CoreF U A.WallIndex c.sel
local notation "Graph" => A.strip.structureGraph A.sideLabel c.G c.sel c.order
local notation "Req" => A.strip.Requests A.sideLabel Parameters.tipIndex c.sel c.order c.which
local notation "Body" => A.FinalFaces c.sel
local notation "Face" => ShortF U A.WallIndex c.sel
local notation "Point" => ShortV (Low (R:=R)) A.WallIndex A.Bottom c.sel

def Founded (A : Pins U K R) (T : StrictTree.Tree U) :=
  T.root = A.owner A.root ∧ ∀ i j, T.adj i j ↔ A.graph.Adj i j

omit [Fintype U] [Fintype K] [Fintype R] in
theorem found (A : Pins U K R) : ∃ T, Founded A T := by
  obtain ⟨p,r⟩ := A.ancestry_at A.root
  let T : StrictTree.Tree U := ⟨p.root,p.prev,fun i => p.depth i,
    fun i n => Nat.cast_lt.mpr (p.before i n)⟩
  have step {i j : U} (h : p.Child i j) : A.graph.Adj i j := by
    have ne : p.entry j ≠ p.port j := by
      intro e
      have z : j = i := (p.host j).symm.trans
        ((congrArg A.owner e).trans ((p.source j).trans h.2))
      exact (p.increases h).ne (congrArg p.depth z.symm)
    obtain ⟨k,e⟩ := A.pair _ _ ne (p.joint j)
    refine ⟨k,?_⟩
    have a := p.host j
    have b := (p.source j).trans h.2
    rcases e with ⟨s,t⟩|⟨s,t⟩
    · rw [s,A.first] at a
      rw [t,A.second] at b
      exact .inr ⟨a,b⟩
    rw [s,A.second] at a
    rw [t,A.first] at b
    exact .inl ⟨b,a⟩
  have edge (k : K) : T.adj (A.graph.left k) (A.graph.right k) := by
    obtain ⟨j,ne,⟨a,b⟩|⟨a,b⟩⟩ := p.cover k
    · have u := p.host j
      have w := p.source j
      rw [a,A.first] at u
      rw [b,A.second] at w
      rw [u,w]
      exact .inl ⟨ne,rfl⟩
    have u := p.host j
    have w := p.source j
    rw [a,A.second] at u
    rw [b,A.first] at w
    rw [u,w]
    exact .inr ⟨ne,rfl⟩
  refine ⟨T,r,fun i j => ?_⟩
  constructor
  · rintro (a|a)
    · obtain ⟨k,b|b⟩ := step (i:=j) (j:=i) a
      · exact ⟨k,.inr b⟩
      exact ⟨k,.inl b⟩
    exact step a
  rintro ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact edge k
  exact Or.symm (edge k)

theorem touched_reverse {b : Batch Disk} {g : Disk → Fin 3} {z : Face → Point → V2}
    {i j : Face} (a : c.Touch b g z i j) : c.Touch b g z j i := by
  obtain ⟨v,⟨u,w,t⟩,p⟩ := a
  exact ⟨v,⟨w,u,t.symm⟩,by rw [Set.inter_comm,p,t]⟩

theorem opened {m : Core → FaceTriple} {a : c.Cabinet m}
    {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3}
    {slots : ∀ d, Req d → ShortBand.Index} {mir : Disk → Bool}
    {s : Seats Graph} {P : Wire → V2 → V2} {D : Disk → ShortBand.Panel → ShortBand.Pt → V2}
    (h : c.landing slots b g W mir a s P D) (inj : Function.Injective c.p) {T : StrictTree.Tree U}
    (base : Founded A T) (i j : Start U) (adj : ShortBand.Profile.Roof.floorAdj T i j) :
    c.Touch b g (c.canvas a b g W P D) (.inl (coreStart Cut i)) (.inl (coreStart Cut j)) := by
  rcases i with i|i <;> rcases j with j|j
  · obtain ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (base.2 i j).mp adj
    · exact c.joined h k
    exact c.touched_reverse (c.joined h k)
  · change i = T.root at adj
    rw [adj,base.1]
    exact c.wall_meets h inj j
  · change j = T.root at adj
    rw [adj,base.1]
    exact c.touched_reverse (c.wall_meets h inj i)
  contradiction

theorem unmixed {m : Core → FaceTriple} {a : c.Cabinet m}
    {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3}
    {slots : ∀ d, Req d → ShortBand.Index} {mir : Disk → Bool}
    {s : Seats Graph} {P : Wire → V2 → V2} {D : Disk → ShortBand.Panel → ShortBand.Pt → V2}
    (h : c.landing slots b g W mir a s P D) {T : StrictTree.Tree U}
    (base : Founded A T) (i j : Start U) (ne : i ≠ j)
    (sep : ¬ ShortBand.Profile.Roof.floorAdj T i j) :
    Disjoint (c.shade b g (c.canvas a b g W P D) (.inl (coreStart Cut i)))
      (c.shade b g (c.canvas a b g W P D) (.inl (coreStart Cut j))) := by
  rw [c.occurrence h,c.occurrence h]
  apply Disjoint.image _ (h.rotations Cut).2.2.2.injOn (Set.subset_univ _) (Set.subset_univ _)
  rcases i with i|i <;> rcases j with j|j
  · exact a.chief.separate i j (fun e => ne (congrArg _ e))
      (fun e => sep ((base.2 i j).mpr e))
  · exact a.chief.detached i j (fun e => sep (e.trans base.1.symm))
  · exact (a.chief.detached j i (fun e => sep (e.trans base.1.symm))).symm
  cases i <;> cases j
  · exact (ne rfl).elim
  · exact a.chief.apart
  · exact a.chief.apart.symm
  exact (ne rfl).elim

end
end VertexDecision.Cap.Pins.StripCore

