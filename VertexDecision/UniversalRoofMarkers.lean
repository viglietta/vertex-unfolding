import VertexDecision.UniversalRoofUpright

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

theorem stand {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3} (valid : ShortBand.Global c.M c.q Wall (rimPos c.sel c.p) c.rank b g W) :
    ∃ (dir : Direction (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (A.strip.shortEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g)) (m : Core → FaceTriple),
      StripSign.Cap.Pins.CoreOrder A c.sel c.p m ∧
      (∀ i, dir.Matches (shortened c.sel c.p b g W) (.inl i) (m i)) ∧ (∀ i, (m i).nondegenerate (Wall i)) := by
  have world := short_realized valid
  obtain ⟨d⟩ := @Direction.exists_of_sphere _ _ _ _ _ _ _ _ world
  have starting : ∃ dir : Direction (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (A.strip.shortEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g), c.rising (c.restrictCore b g dir) none := by
    by_cases h : c.rising (c.restrictCore b g d) none
    · exact ⟨d,h⟩
    exact ⟨d.flip,h⟩
  obtain ⟨dir,up⟩ := starting
  have own (u : U) : ∃ x, A.owner x = u := by
    obtain ⟨i,q⟩ := world.occupied (.inl (.inl u))
    rcases i with (x|y)|v
    · exact False.elim q
    · change A.plates.uses u y at q
      obtain ⟨x,m,_⟩ := q
      exact ⟨x,m⟩
    contradiction
  choose x hx using own
  choose other ho using (fun i : Core => dir.select_triple world (.inl i))
  let m : Core → FaceTriple
    | .inl u => ⟨c.p (.inr (A.point (x u))),c.p (.inr (A.point (A.along (x u)))),
        c.p (.inr (A.point (A.along (A.along (x u)))))⟩
    | .inr none => c.wallMark false
    | .inr (some e) => if e = Cut then c.wallMark true else other (.inr (some e))
  have ok (i : Core) : dir.Matches (shortened c.sel c.p b g W) (.inl i) (m i) := by
    rcases i with u|(_|e)
    · have a := c.directed_floor dir up W (x u)
      rw [hx] at a
      exact a
    · exact c.directed_wall dir up W false
    by_cases n : e = Cut
    · subst e
      simpa only [m,ite_true] using
        (show dir.Matches (shortened c.sel c.p b g W) (.inl (.inr (some Cut))) (c.wallMark true) from
          c.directed_wall dir up W true)
    simpa only [m,ite_eq_right n] using (ho (.inr (some e))).1
  have same (i : Core) : FaceOn (shortened c.sel c.p b g W) (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (.inl i) = Wall i := by
    ext y
    constructor
    · rintro ⟨x|x,t,rfl⟩
      · exact ⟨x,t,rfl⟩
      contradiction
    rintro ⟨x,t,rfl⟩
    exact ⟨.inl x,t,rfl⟩
  refine ⟨dir,m,⟨?_,?_⟩,ok,fun i => (same i) ▸ (ok i).nondegenerate world⟩
  · intro u
    exact ⟨x u,_,hx u,by rw [A.stays,A.stays],A.long _,A.plates.next_ne _,rfl⟩
  · intro i
    change m (coreStart (splitEdge A.sideLabel c.sel) (.inr i)) = c.wallMark i
    cases i <;> simp [m,coreStart,Shell.firstWall,Shell.filler]

end
end VertexDecision.Cap.Pins.StripCore

