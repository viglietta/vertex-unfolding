import VertexDecision.DiskShortRims
import VertexDecision.UniversalRampLaunch

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Branches Flare Outline DiskSection Cap.Links
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option Elab.async false

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore) [plan : JointPlan c]
local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Cut" => splitEdge A.sideLabel c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "Peg" => c.shortPin plan.chart
local notation "Core" => CoreF U A.WallIndex c.sel

structure ShortFiller (e : SurfaceE A.WallIndex c.sel) (m : FaceTriple) (f : V3 → V2) : Prop where
  rigid : ∀ a b, Wall (Shell.filler e) a → Wall (Shell.filler e) b →
    sq2 (f a-f b) = sq3 (a-b)
  direct : m.positive f
  edge : Wall (Shell.filler e) (Peg (e,false)) ∧ Wall (Shell.filler e) (Peg (e,true))
  distinct : f (Peg (e,false)) ≠ f (Peg (e,true))
  support : Cell.Almost (polygon (Wall (Shell.filler e)) f)
    (f (Peg (e,false))) (f (Peg (e,true))) (DiskArms.tilt c.M)
  size : ∀ i x, Wall (Shell.filler e) x → sq2 (f x-f (Peg (e,i))) ≤ c.allowance^2

theorem shortPeg_ne (e : SurfaceE A.WallIndex c.sel) : Peg (e,false) ≠ Peg (e,true) := by
  let d := fun (i : Bool) => A.strip.address A.sideLabel c.sel c.order plan.chart Parameters.tipIndex c.which (request e i)
  have eq (i) : (d i).2 = (A.strip.structureGraph A.sideLabel c.G c.sel c.order).port (e,i) := by
    have h := A.strip.endpoints A.sideLabel Parameters.tipIndex c.sel c.order c.which c.G c.ready.hits (request e i)
    rw [(request_eta e i).1,(request_eta e i).2] at h
    exact (A.strip.disk_fixed A.sideLabel c.sel c.order plan.chart Parameters.tipIndex c.which (request e i)).trans h
  have ne : (d false).2 ≠ (d true).2 := by
    rw [eq,eq]
    exact no_loop (exact_tree _ _ _ _ c.ready.spans) (e,false)
  intro same
  rcases c.ready.space.order _ _ ne with a|a
  · obtain ⟨_,_,l⟩ := c.ready.space.separate _ _ a
    exact (l (d false).1 (d true).1).ne (congrArg _ same)
  obtain ⟨_,_,l⟩ := c.ready.space.separate _ _ a
  exact (l (d true).1 (d false).1).ne (congrArg _ same.symm)

private theorem directed {s : V3 → Prop} {ε : ℝ} {x y : V3} {m : FaceTriple}
    (p : CopyAt ε s x y) (a : m.nondegenerate s) :
    ∃ f : V3 → V2, (∀ u v, s u → s v → sq2 (f u-f v) = sq3 (u-v)) ∧ m.positive f ∧
      Cell.Almost (polygon s f) (f x) (f y) ε := by
  obtain ⟨g,rigid,ap⟩ := p.support
  obtain ⟨n,k,i,j,b,r⟩ := ap
  have good : Cell.Almost (polygon s g) (g x) (g y) ε := ⟨n,k,i.hull,j.hull,b,r⟩
  rcases a.choose g rigid with d|d
  · exact ⟨g,rigid,d,good⟩
  refine ⟨flipPoint ∘ g,?_,d,?_⟩
  · intro u v hu hv
    rw [Function.comp_apply,Function.comp_apply,flip_sq]
    exact rigid u v hu hv
  have ap := flipped_almost (show Cell.Almost (g '' {p | s p}) (g x) (g y) ε from
    ⟨n,k,i,j,b,r⟩)
  obtain ⟨n,k,i,j,b,r⟩ := ap
  rw [polygon,Set.image_comp]
  exact ⟨n,k,i.hull,j.hull,b,r⟩

private theorem rigid_ne {x y : V3} {u v : V2} (p : sq2 (u-v) = sq3 (x-y)) (ne : x ≠ y) :
    u ≠ v := by
  rintro rfl
  simp only [sub_self,sq2,dot2,Prod.fst_zero,Prod.snd_zero,sq3,dot3,
    Prod.fst_sub,Prod.snd_sub,← sq] at p
  apply ne
  have a := sq_nonneg (x.1-y.1)
  have b := sq_nonneg (x.2.1-y.2.1)
  have d := sq_nonneg (x.2.2-y.2.2)
  exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
    (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
      (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))))

theorem build_short_filler (flex : c.Flexible) (e : SurfaceE A.WallIndex c.sel) (ne : e ≠ Cut)
    (m : FaceTriple) (h : m.nondegenerate (Wall (Shell.filler e))) :
    ∃ f : V3 → V2, c.ShortFiller e m f := by
  have a := flex plan.chart e ne
  obtain ⟨f,r,d,s⟩ := directed a h
  refine ⟨f,r,d,⟨a.first,a.second⟩,rigid_ne (r _ _ a.first a.second) (c.shortPeg_ne e),s,?_⟩
  intro i x hx
  have hi : Wall (Shell.filler e) (Peg (e,i)) := by cases i; exact a.first; exact a.second
  exact (r _ _ hx hi).le.trans ((c.small_core _ _ _ hx hi).trans
    (pow_le_pow_left₀ c.core_pos.le c.allowance_bounds.2 2))

end
end VertexDecision.Cap.Pins.StripCore
