import VertexDecision.TenAssembly
import VertexDecision.DiskBudget
import VertexDecision.StripBuildOrder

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
    (c : A.StripCore)
local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Cut" => splitEdge A.sideLabel c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "Peg" => A.strip.pin A.sideLabel c.sel c.order c.p Parameters.tipIndex c.which
local notation "Core" => CoreF U A.WallIndex c.sel

structure Filler (e : SurfaceE A.WallIndex c.sel) (m : FaceTriple) (f : V3 → V2) : Prop where
  rigid : ∀ a b, Wall (Shell.filler e) a → Wall (Shell.filler e) b →
    sq2 (f a-f b) = sq3 (a-b)
  direct : m.positive f
  edge : Wall (Shell.filler e) (Peg (e,false)) ∧ Wall (Shell.filler e) (Peg (e,true))
  distinct : f (Peg (e,false)) ≠ f (Peg (e,true))
  support : Cell.Almost (polygon (Wall (Shell.filler e)) f)
    (f (Peg (e,false))) (f (Peg (e,true))) (DiskArms.tilt c.M)
  size : ∀ i x, Wall (Shell.filler e) x → sq2 (f x-f (Peg (e,i))) ≤ c.allowance^2

private theorem spatial_ne {F D : Type} {walls : F → V3 → Prop} {rim : D → Fin 3 → V3}
    {M q : ℝ} {rank : D → ℝ} (h : Spacing M q walls rim rank)
    {d e : D} (ne : d ≠ e) (i j) : rim d i ≠ rim e j := by
  intro eq
  rcases h.order _ _ ne with a|a
  · obtain ⟨_,_,l⟩ := h.separate _ _ a
    exact (l i j).ne (congrArg _ eq)
  obtain ⟨_,_,l⟩ := h.separate _ _ a
  exact (l j i).ne (congrArg _ eq.symm)

theorem peg_ne (e : SurfaceE A.WallIndex c.sel) : Peg (e,false) ≠ Peg (e,true) := by
  obtain ⟨r,eq⟩ := A.strip.allocate A.sideLabel c.sel c.order c.p Parameters.tipIndex
    c.which c.G c.ready.hits
  rw [← eq]
  exact spatial_ne c.ready.space (no_loop (exact_tree _ _ _ _ c.ready.spans) (e,false)) _ _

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

private theorem control_size {U E D : Type} {u : Fintype U} {e : Fintype E}
    {M δ : ℝ} {walls : Shell.Core U E → V3 → Prop} {rim : D → Fin 3 → V3} {s : E}
    (a : @Shell.Clear U E D u e M δ walls rim s) :
    0 < δ ∧ (∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ δ^2) :=
  ⟨a.positive,a.small⟩

theorem small_core (f : Core) (x y) (u : Wall f x) (v : Wall f y) :
    sq3 (x-y) ≤ (4*c.L)^2 := (control_size c.ready.clear).2 f x y u v

theorem core_pos : 0 < 4*c.L := (control_size c.ready.clear).1

theorem filler_open (e : SurfaceE A.WallIndex c.sel) (ne : e ≠ Cut)
    (m : FaceTriple) (h : m.nondegenerate (Wall (Shell.filler e))) :
    ∃ f : V3 → V2, c.Filler e m f := by
  have a := c.ready.supports e ne
  obtain ⟨f,r,d,s⟩ := directed a h
  refine ⟨f,r,d,⟨a.first,a.second⟩,rigid_ne (r _ _ a.first a.second) (c.peg_ne e),s,?_⟩
  intro i x hx
  have hi : Wall (Shell.filler e) (Peg (e,i)) := by cases i; exact a.first; exact a.second
  exact (r _ _ hx hi).le.trans ((c.small_core _ _ _ hx hi).trans
    (pow_le_pow_left₀ c.core_pos.le c.allowance_bounds.2 2))

end
end VertexDecision.Cap.Pins.StripCore
