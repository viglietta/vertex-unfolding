import VertexDecision.ScreenBase

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare WallLine Outline Patch Filter _root_.Topology Separation Transverse
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
variable {δ : ℝ → ℝ} {w : U → ℝ} {ε h r d : ℝ}
variable {j : A.Tile} {sel : Nonroot j → Fin 3} {S : A.Design sel}
open DiskSection Plates
variable {ν depth M θ : ℝ} {τ : A.Lift sel} {C : Cladding A.WallIndex sel}
local notation "Node" => CoreV (Belt R) A.WallIndex A.Bottom sel
local notation "SideSet" => CoreF U A.WallIndex sel
local notation "Marker" => UnitDisk A.WallIndex sel
local notation "Y" => D.platform X pos δ S h ν d 0
local notation "P" => D.scaffold X pos δ S h ν depth d 0 τ
local notation "Y0" => D.sheetAt X pos δ S h ν depth d 0 τ
local notation "O" => A.plan.Overlay A.plates.special (D.low X pos d) (D.centers X pos S ν d)
  (D.lifted X pos h 0 d) (D.dips X pos S h ν d 0) (δ d) Y
variable [Fintype K] [Fintype U]
local notation "Uses" => A.plan.coreUses A.plates.special sel S.order A.foundation A.tile_count
local notation "Walls" => A.plan.coreFace A.plates.special sel S.order A.foundation A.tile_count
local notation "Room" => A.plan.CoreGeometry A.plates.special sel S.order A.foundation A.tile_count
local notation "Roof" => A.plan.roof A.plates.special
local notation "Mouth" => D.realPoint X pos δ S h ν depth d 0 τ
set_option maxHeartbeats 780000

theorem contains_point (u : A.Upright (X d) (pos d) (δ d) w)
    (f : SideSet) : ∃ x, Uses f x := by
  rcases core_cases A.plates.special sel f with ⟨i,rfl⟩|⟨j,rfl⟩|⟨z,rfl⟩
  · obtain ⟨_,_,_,⟨x,p,_⟩,_⟩ := (u.width i).2
    exact ⟨.inr x,p⟩
  · exact ⟨.inr _,(A.plan.uses_ground _ _ _ _ _ j _).mpr (.inl rfl)⟩
  have z0 : ∃ i, A.plan.holds A.plates.special sel S.order z i := by
    rcases z with j|⟨k,c⟩
    · exact ⟨_,_,.inl rfl,rfl⟩
    obtain ⟨t,h⟩ := (by decide : ∀ k : Row, ∃ t, t ∈ Patch.cycle k) k
    exact ⟨_,t,h,rfl⟩
  obtain ⟨i,h⟩ := z0
  exact ⟨_,(A.plan.uses_top _ _ _ _ _ _ i).mpr h⟩

omit [Fintype K] [Fintype U] [Fintype R] in
theorem original_hole (v : Apex A) (e : Old A.Tile A.WallIndex) :
    Set.range (fun i : Fin 3 => v (.inr (i,e))) = v '' hole (Belt R) e := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨_,?_,rfl⟩
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl <;> simp [hole]
  rintro ⟨x,m,rfl⟩
  simp only [hole,Set.mem_insert_iff,Set.mem_singleton_iff] at m
  rcases m with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  exact ⟨2,rfl⟩

theorem original_compatible
    (g : D.Built X pos δ w ε) (k : D.Aligned X pos ε d)
    (u : A.Upright (X d) (pos d) (δ d) w)
    (s : ∀ j, Small (D.rate j) h 0)
    (o : O) (p : Reference M (D.H+h) θ (rimPos sel P))
    (a : A.plan.Under A.plates.special sel Y Y0)
    (c0 : Cladding A.WallIndex sel) (f : SideSet) (e : Old A.Tile A.WallIndex) :
    Compatible (D.H+h) {x | Walls P f x} (Set.range (Mouth (.inl e))) := by
  have hp := (s none).rise
  have inj := p.axis (Cap.along e : Marker)
  have area := (p.shape (Cap.along e : Marker)).area
  change Compatible _ _ (Set.range (fun i => Y (.inr (i,e))))
  rw [original_hole]
  rcases core_cases A.plates.special sel f with ⟨i,rfl⟩|⟨j,rfl⟩|⟨z,rfl⟩
  · rw [scaffold,A.plan.lower_plate]
    left
    intro x hx hy
    exfalso
    clear hy
    induction hx with
    | vertex m =>
      obtain ⟨⟨b,_,rfl⟩,e⟩ := m
      linarith [k.tall b]
    | between _ _ _ _ _ ih _ => exact ih
  · rw [scaffold,A.plan.as_wall _ _ _ _ _ _ j a c0]
    exact (D.peak_attached X pos δ h 0 d _ _).old_compatible g k u s o
      (peak_test sel (g.rising k).1 s o) j e area (inj.ne (by decide : (2:Fin 3) ≠ 0))
  rw [scaffold,A.plan.as_tile]
  obtain ⟨cover,rich⟩ := a.shell S.order z (o.span _)
  have tri : Patch.Span Y (hole (Belt R) e) := ⟨_,_,_,rfl,area⟩
  refine cover.protect tri (A.plan.roof_outside _ _ _) (A.plan.hole_outside _ _ _)
    (o.opening _ _) rich ?_ ?_ ?_
  · rintro _ ⟨i,_,rfl⟩
    exact scaffold_top (δ := δ) (S := S) (ν := ν) (depth := depth) (τ := τ) k hp (.inl i)
  · intro i he
    obtain ⟨l,eq⟩ := (original_hole Y e).symm ▸ (show Y i ∈ Y '' hole (Belt R) e from ⟨_,he,rfl⟩)
    rw [← eq]
    exact p.high (Cap.along e : Marker) l
  · have get (i) (t : i ∈ hole (Belt R) e) : ∃ l : Fin 3, i = .inr (l,e) := by
      simp only [hole,Set.mem_insert_iff,Set.mem_singleton_iff] at t
      rcases t with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      exact ⟨2,rfl⟩
    intro i hi j hj ne
    obtain ⟨m,rfl⟩ := get _ hi
    obtain ⟨n,rfl⟩ := get _ hj
    exact congrArg (fun l => Sum.inr (l,e)) (inj (a₁ := m) (a₂ := n) ne)

end VertexDecision.Cap.Pins.Parameters
