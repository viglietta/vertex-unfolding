import VertexDecision.UniversalRoofMerge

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

open SectorOrder

def Record (slots : ∀ d, Req d → ShortBand.Index) (x : CoreV (Low (R:=R)) A.WallIndex A.Bottom c.sel)
    (i j : Face) :=
  (∃ k : K, x = .inr (A.point (A.pin (.inl k))) ∧
    EitherWay (c.bottom (A.graph.left k)) (c.bottom (A.graph.right k)) i j) ∨
  (∃ b : Bool, x = .inr (A.point (rootPin A b)) ∧
    EitherWay (c.bottom (A.owner A.root)) (c.wall b) i j) ∨
  ∃ d, ∃ r : Req d, x = socket c.sel d (c.shortLabel d r) ∧
    EitherWay (c.shortRequest d r) (c.shortSide d (slots d r)) i j

theorem record_symm {slots : ∀ d, Req d → ShortBand.Index}
    {x : CoreV (Low (R:=R)) A.WallIndex A.Bottom c.sel}
    {i j : Face} (p : c.Record slots x i j) : c.Record slots x j i := by
  rcases p with ⟨k,e,a⟩|⟨k,e,a⟩|⟨d,k,e,a⟩
  · exact .inl ⟨k,e,Or.symm a⟩
  · exact .inr (.inl ⟨k,e,Or.symm a⟩)
  exact .inr (.inr ⟨d,k,e,Or.symm a⟩)

theorem contact_base {m : Core → FaceTriple} (a : c.Cabinet m)
    (b : Batch Disk) (g : Disk → Fin 3) (slots : ∀ d, Req d → ShortBand.Index)
    (inj : Function.Injective c.p) {T : StrictTree.Tree U} (base : Founded A T)
    {x : CoreV (Low (R:=R)) A.WallIndex A.Bottom c.sel} (i j : Start U)
    (adj : ShortBand.Profile.Roof.floorAdj T i j)
    (p : FrameInvariant.Single (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (.inl x) (.inl (coreStart Cut i)) (.inl (coreStart Cut j))) :
    c.Record slots x (.inl (coreStart Cut i)) (.inl (coreStart Cut j)) := by
  rcases i with i|i <;> rcases j with j|j
  · obtain ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (base.2 i j).mp adj
    · obtain ⟨l,r⟩ := c.arm_start b g k
      exact .inl ⟨k,Sum.inl.inj (p _ l r),.inl ⟨rfl,rfl⟩⟩
    obtain ⟨l,r⟩ := c.arm_start b g k
    exact .inl ⟨k,Sum.inl.inj (p _ r l),.inr ⟨rfl,rfl⟩⟩
  · change i = T.root at adj
    rw [adj,base.1] at p ⊢
    obtain ⟨l,r⟩ := c.foot_used a b g inj j
    exact .inr (.inl ⟨j,Sum.inl.inj (p _ r l),.inl ⟨rfl,rfl⟩⟩)
  · change j = T.root at adj
    rw [adj,base.1] at p ⊢
    obtain ⟨l,r⟩ := c.foot_used a b g inj i
    exact .inr (.inl ⟨i,Sum.inl.inj (p _ l r),.inr ⟨rfl,rfl⟩⟩)
  contradiction

theorem contact_cross {m : Core → FaceTriple} {a : c.Cabinet m}
    {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3}
    {slots : ∀ d, Req d → ShortBand.Index} {mir : Disk → Bool}
    {s : Seats Graph} {P : Wire → V2 → V2} {D : Disk → ShortBand.Panel → ShortBand.Pt → V2}
    (h : c.landing slots b g W mir a s P D) (assigned : c.Assigned b g slots) (inj : Function.Injective c.p)
    (T : StrictTree.Tree U) {x : CoreV (Low (R:=R)) A.WallIndex A.Bottom c.sel}
    (i : Core) (d : Disk) (j : ShortBand.Panel)
    (adj : (ShortBand.Profile.Roof.tree (s.dock (exact_tree _ _ _ _ c.ready.spans) Cut b) (c.counter slots) T).adj (.inl i) (.inr (d,j)))
    (p : FrameInvariant.Single (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (.inl x) (.inl i) (.inr (d,j))) :
    c.Record slots x (.inl i) (.inr (d,j)) := by
  obtain ⟨v,rfl,rfl,rfl⟩ := (ShortBand.Profile.Roof.cross_adj _ _ _ _ _).mp adj
  have l := c.arm h assigned inj v
  exact .inr (.inr ⟨_,c.desk v,Sum.inl.inj (p _ l.1 l.2.1),.inl ⟨c.desk_face v,rfl⟩⟩)

theorem classify {m : Core → FaceTriple} {a : c.Cabinet m}
    {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3}
    {slots : ∀ d, Req d → ShortBand.Index} {mir : Disk → Bool}
    {s : Seats Graph} {P : Wire → V2 → V2} {D : Disk → ShortBand.Panel → ShortBand.Pt → V2}
    (h : c.landing slots b g W mir a s P D) (assigned : c.Assigned b g slots) (inj : Function.Injective c.p)
    {T : StrictTree.Tree U} (base : Founded A T)
    (x : CoreV (Low (R:=R)) A.WallIndex A.Bottom c.sel) (i j : Face)
    (r : ShortRimContact (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (c.canvas a b g W P D) x i j) : c.Record slots x i j := by
  obtain ⟨ne,p,cases',u,v,k⟩ := r
  have adj : (ShortBand.Profile.Roof.tree (s.dock (exact_tree _ _ _ _ c.ready.spans) Cut b) (c.counter slots) T).adj i j := by
    by_contra sep
    exact Set.disjoint_left.mp ((c.assembled_exact h assigned inj base i j ne).2 sep)
      (subset_convexHull ℝ _ ⟨_,u,rfl⟩) (subset_convexHull ℝ _ ⟨_,v,k.symm⟩)
  rcases i with i|⟨d,i⟩ <;> rcases j with j|⟨e,j⟩
  · obtain ⟨l,r⟩ := c.core_match b slots s T adj
    obtain ⟨i,rfl⟩ := c.primary i l
    obtain ⟨j,rfl⟩ := c.primary j r
    exact c.contact_base a b g slots inj base i j
      ((ShortBand.Profile.Roof.floor_match _ _ _ i j).mp adj) p
  · exact c.contact_cross h assigned inj T i e j adj p
  · exact c.record_symm (c.contact_cross h assigned inj T j d i (Or.symm adj)
      (fun _ a b => p _ b a))
  rcases cases' with ⟨_,k⟩|⟨_,k⟩ <;> contradiction

end
end VertexDecision.Cap.Pins.StripCore

