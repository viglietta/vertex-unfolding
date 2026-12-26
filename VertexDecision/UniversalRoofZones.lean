import VertexDecision.UniversalRoofCabinet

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

theorem supply_zone {m : Core → FaceTriple} (a : c.Cabinet m) (i : Core) :
    polygon (Wall i) (a.printed i) ⊆ (c.supply a (c.sectionOf i)).region := by
  by_cases e : c.sectionOf i = Cut
  · obtain ⟨j,rfl⟩ := c.primary i e
    rw [c.whole,supply,dite_eq_left rfl]
    intro x hx
    apply Set.mem_iUnion.mpr
    refine ⟨j,?_⟩
    rcases j with u|(_|_) <;> exact hx
  rw [supply,dite_eq_right e]
  exact (show polygon (Wall i) (a.printed i) ⊆
    polygon (Wall (Shell.filler (c.sectionOf i))) (a.printed (Shell.filler (c.sectionOf i)))
    from by
      conv_lhs => rw [c.secondary i e])

theorem pin_private {m : Core → FaceTriple} (a : c.Cabinet m) (v : End Wire) (i : Core) (p : c.sectionOf i = v.1)
    (h : (c.supply a v.1).endPt v.2 ∈ polygon (Wall i) (a.printed i)) :
    i = Seats.exterior Cut v := by
  rcases v with ⟨e,b⟩
  change c.sectionOf i = e at p
  by_cases eq : e = Cut
  · rw [eq] at h p ⊢
    obtain ⟨j,rfl⟩ := c.primary i p
    rw [c.mainWall]
    apply congrArg _
    change (c.supply a Cut).endPt b ∈ _ at h
    rw [supply,dite_eq_left rfl] at h
    apply a.chief.privateExit b j
    rcases j with u|(_|_) <;> exact h
  rw [c.auxWall eq,← p]
  exact c.secondary i (p.trans_ne eq)

theorem pin_used {m : Core → FaceTriple} (a : c.Cabinet m) (v : End Wire) : Wall (Seats.exterior Cut v) (Peg v) := by
  rcases v with ⟨e,b⟩
  by_cases eq : e = Cut
  · subst e
    rw [c.mainWall]
    cases b
    · exact a.chief.edge false
    exact a.chief.edge true
  rw [c.auxWall eq]
  cases b
  · exact (a.minor _ eq).edge.1
  exact (a.minor _ eq).edge.2

theorem printed {m : Core → FaceTriple} (a : c.Cabinet m) (i : Core) : (∀ x y, Wall i x → Wall i y →
    sq2 (a.printed i x - a.printed i y) = sq3 (x-y)) ∧ (m i).positive (a.printed i) := by
  by_cases e : c.sectionOf i = Cut
  · obtain ⟨j,rfl⟩ := c.primary i e
    refine ⟨?_,a.chief.direct j⟩
    rcases j with u|(_|_)
    · exact a.chief.rigid (.inl u)
    · exact a.chief.rigid (.inr false)
    exact a.chief.rigid (.inr true)
  have h := a.minor _ e
  rw [c.secondary i e]
  exact ⟨h.rigid,h.direct⟩

end
end VertexDecision.Cap.Pins.StripCore

