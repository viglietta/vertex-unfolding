import VertexDecision.UniversalRampSide

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Branches Flare Outline DiskSection Cap.Links
open scoped Classical
section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option Elab.async false

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore)
local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Cut" => splitEdge A.sideLabel c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "Peg" => A.strip.pin A.sideLabel c.sel c.order c.p Parameters.tipIndex c.which
local notation "Core" => CoreF U A.WallIndex c.sel
open Parameters WallLine Filter _root_.Topology Separation Transverse Plates Patch
variable {D : A.Parameters} {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
    {δ : ℝ → ℝ} {w : U → ℝ} {B L M ε ρ t h ν depth d r : ℝ}
    {j : A.Tile} {sel : Nonroot j → Fin 3} {S : A.Design sel}
    {G : Links A.Tile (Nonroot j)} {τ : A.Lift sel} {C : Cladding A.WallIndex sel}


omit [Fintype K] in
private theorem tune_near {r : ℝ} (positive : 0 < r) (f : A.UprightFamily X pos δ w) (sel : Nonroot j → Fin 3) (B : ℝ) :
    ∃ (D : A.Parameters) (L M t ε ρ : ℝ), D.Tuned X pos δ w sel B L M t ε ρ ∧ 4*ε < r := by
  obtain ⟨H,hh,_,u⟩ := f.build_folded ((pos 0 (A.point A.root)).2.2 + 4*(B+1))
  obtain ⟨L,b⟩ := range_exists (A := A) (X 0) (pos 0) H
  obtain ⟨ρ,p,_,s⟩ := Cell.choose_small rationals f.margin
  let R₀ := Shell.range U (SurfaceE A.WallIndex sel) (4*L)
  obtain ⟨n,q⟩ := exists_nat_gt (max 10000 (480*R₀/(6*ρ)))
  let M : ℝ := n
  have large : 10000 ≤ M := (le_max_left _ _).trans q.le
  have mp : 0 < M := by linarith
  have tiny : 3*DiskArms.theta M*R₀ ≤ 6*ρ := by
    have a : 480*R₀/(6*ρ) ≤ M := (le_max_right _ _).trans q.le
    rw [div_le_iff₀ (by positivity)] at a
    rw [DiskArms.theta,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ mp]
    linarith
  obtain ⟨m,r'⟩ := exists_nat_gt (max (8*(B+4*L)) (2*M*R₀))
  have tilt : 0 < DiskArms.tilt M := by unfold DiskArms.tilt; positivity
  have e : ∀ᶠ ε : ℝ in 𝓝 0, ε < ρ ∧ ε < 1/16 ∧ ε < DiskArms.tilt M/32 :=
    (gt_mem_nhds p).and ((gt_mem_nhds (by norm_num)).and (gt_mem_nhds (by positivity)))
  have k : ∀ᶠ ε : ℝ in 𝓝 0, ε < r/4 := gt_mem_nhds (by positivity)
  obtain ⟨ε,⟨D,rfl,good,bend⟩,⟨a,c,v⟩,l⟩ := (u.and ((e.and k).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨D,L,M,m,ε,ρ,⟨good,bend,hh,b,s,a.le,c.le,by linarith,large,
    natCast_mem _ n,natCast_mem _ m,tiny,(le_max_right _ _).trans r'.le,(le_max_left _ _).trans r'.le⟩,by linarith only [l]⟩

theorem prepare (up : A.UprightFamily X pos δ w) (B : ℝ)
    (rise : (pos 0 (A.point A.plates.start)).2.2 < (pos 0 (A.point A.root)).2.2) :
    ∃ (c : A.StripCore) (d : ℝ),
      ScalarQ d ∧ outlineFloor c.p = pos d ∧ A.Upright (X d) (pos d) (δ d) w ∧
      8*(B+4*c.L) ≤ c.t ∧ c.Opening B := by
  obtain ⟨G,sel,tree,hit,_⟩ := A.strip.generate A.sideLabel A.tile_count
  obtain ⟨D,L,M,t,ε,ρ,z,small⟩ := tune_near (sub_pos.mpr rise) up sel B
  have grow : ∀ᶠ d : ℝ in 𝓝[>] 0, 4*ε < (pos d (A.point A.root)).2.2 -
      (pos d (A.point A.plates.start)).2.2 := by
    have c : ContinuousAt (fun d => (pos d (A.point A.root)).2.2 -
        (pos d (A.point A.plates.start)).2.2) 0 :=
      ((up.spatial _).snd.snd).sub ((up.spatial _).snd.snd)
    exact (c.eventually (lt_mem_nhds small)).filter_mono nhdsWithin_le_nhds
  obtain ⟨h,qh,k⟩ := small_Q (StripSide.Cap.Pins.Parameters.Tuned.simultaneous z hit tree)
  obtain ⟨ν,qn,S,f,m⟩ := small_Q k
  obtain ⟨depth,qp,v⟩ := small_Q m
  obtain ⟨d,qd,u,high,tall⟩ := small_Q (v.and (grow.and (tall_limit up z.high)))
  obtain ⟨r,qr,all⟩ := small_Q u
  obtain ⟨τ,C,deck⟩ := all.1.exists_deck
  obtain ⟨which,rank,_,params⟩ := all.1.install z deck f hit tree qh qn qp qd qr (all.2 τ C deck)
  let c : A.StripCore := ⟨sel,G,tree,S.order,_,M,_,t,L,which,rank,params⟩
  refine ⟨c,d,qd,rfl,all.1.upright,z.long,?_,?_⟩
  · intro i
    exact StripSide.Cap.Pins.Parameters.plate (order:=S.order) (pos:=pos) (d:=d)
      (v:=StripSide.Cap.Pins.Parameters.platform D X pos δ S h ν d r) (C:=C) i
  · intro mk good b
    exact starting_template (which:=which) (order:=S.order) (C:=C)
      z.built all.1.aligned all.1.upright deck.placed all.1.safe
      (by linarith only [all.1.upper]) tall high mk good b

end
end VertexDecision.Cap.Pins.StripCore
