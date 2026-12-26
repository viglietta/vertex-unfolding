import VertexDecision.WallEnds
import VertexDecision.WallSpacing

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare
open scoped Classical

variable {V T P U B : Type} {r : T}
variable {L : Outline V T P} {special : P} {sel : Nonroot r → Fin 3}
variable [Fintype P] [Fintype T] {order : Ordinary P sel → Bool}
variable {C : Walls.Base L.perm B U} {count : Fintype.card T + 2 = Fintype.card (Option P)}

theorem touches_floor {e : SurfaceE P sel} {x : B}
    (t : L.coreUses special sel order C count (Shell.filler e) (.inr x)) :
    ∃ p, e = along (second p) := by
  rcases e with (((i|p)|p)|(i|j|k))|(i|j) <;> first | exact ⟨_,rfl⟩ | exact False.elim t

theorem touches_post {j : Option P} {d : UnitDisk P sel} {i : Fin 3}
    (t : L.coreUses special sel order C count (.inr (wallIndex special sel j)) (socket sel d i)) :
    ∃ b p, ∃ k : Bool, host special b p = j ∧
      socket (V := V) (B := B) sel d i =
      .inl (Patch.corner (Cap.S b p (if k then 2 else 0))) := by
  unfold socket at t
  rw [L.uses_wall] at t
  rcases t with e|e|⟨b,p,z,h,n,g⟩
  · cases e
  · cases e
  rcases (by omega : z=0 ∨ z=2) with rfl|rfl
  · exact ⟨b,p,false,h,congrArg Sum.inl (Sum.inl.inj g)⟩
  · exact ⟨b,p,true,h,congrArg Sum.inl (Sum.inl.inj g)⟩

end VertexDecision.Cap.Outline

namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Slice Plates WallLine Outline Filter _root_.Topology
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
variable {δ : ℝ → ℝ} {w : U → ℝ} {ε h r d : ℝ}
open Flare.Sections (Form)
set_option synthInstance.maxSize 16384

variable {v : Apex A} {T : A.Tile} {sel : Nonroot T → Fin 3}
variable {order : Ordinary A.WallIndex sel → Bool} {C : Cladding A.WallIndex sel}
variable [Fintype K] [Fintype U]
open DiskSection

variable (m : D.Attached X pos δ h r d v)
variable (inj : Function.Injective (assign (pos d) v C))

include inj in
theorem touches {e : SurfaceE A.WallIndex sel} {a : U} {x : V3}
    (t : joined order (pos d) v C (Shell.filler e) x)
    (l : joined order (pos d) v C (.inl a) x) :
    ∃ p, e = Cap.along (Cap.second p) := by
  obtain ⟨i,h,rfl⟩ := t
  obtain ⟨b|b,u,k⟩ := l
  · exact False.elim u
  obtain rfl := inj k
  exact touches_floor h

include inj in
theorem adjacent_wall {j : Option A.WallIndex} {a : U} {x : V3}
    (t : faceWall order (pos d) v C j x)
    (l : joined order (pos d) v C (.inl a) x) :
    A.adjacent (A.plates.mark j) a := by
  obtain ⟨i,h,rfl⟩ := t
  obtain ⟨b|b,u,k⟩ := l
  · exact False.elim u
  obtain rfl := inj k
  rw [A.plan.uses_ground] at h
  rcases h with rfl|rfl
  · exact .inl u
  · right
    rw [← A.plates.marked]
    exact u

include m inj in
theorem Attached.rim_at {j : Option A.WallIndex} {f : UnitDisk A.WallIndex sel} {i : Fin 3}
    (t : faceWall order (pos d) v C j (rimPos sel (assign (pos d) v C) f i)) :
    ∃ b z, rimPos sel (assign (pos d) v C) f i = D.post X pos δ h r d j b z := by
  obtain ⟨x,a,e⟩ := t
  have b : x = socket sel f i := inj e
  subst x
  obtain ⟨b,p,z,rfl,k⟩ := touches_post a
  refine ⟨b,z,?_⟩
  unfold rimPos
  rw [k]
  change topPos v C (Patch.corner (Cap.S b p (if z then 2 else 0))) = _
  rw [on_corner,m.post]

set_option maxHeartbeats 800000 in
include m inj in
theorem Attached.clear {ρ B M : ℝ} (g : D.Built X pos δ w ε)
    (u : A.Upright (X d) (pos d) (δ d) w)
    (slack : A.slack (X 0) w ρ) (leρ : ε ≤ ρ) (fit : D.Fits X pos δ w ρ h r d)
    (bp : 0 < B) (diam : ∀ x, cube B (assign (pos d) v C x))
    (tiny : 3*DiskArms.theta M*Shell.range U (SurfaceE A.WallIndex sel) (4*B) ≤ 6*ρ) :
    Shell.Clear M (4*B) (joined order (pos d) v C) (rimPos sel (assign (pos d) v C))
      (splitEdge A.plates.special sel) := by
  refine ⟨by positivity,?_,?_⟩
  · rintro f _ _ ⟨x,_,rfl⟩ ⟨y,_,rfl⟩
    exact cube_distance (diam x) (diam y)
  intro e ne a x wall base
  obtain ⟨p,rfl⟩ := touches inj wall base
  have ns : p ≠ A.plates.special := fun t => ne (by rw [t]; rfl)
  rw [other_face ns] at wall ⊢
  have ep := adjacent_wall inj wall base
  have l := g.freeWidth slack leρ ep
  let z := 3*DiskArms.theta M*Shell.range U (SurfaceE A.WallIndex sel) (4*B)
  have cmp : w a - 6*ρ ≤ w a-z := sub_le_sub_left tiny _
  refine ⟨w a-z,l.le.trans cmp,?_,?_⟩
  · rw [plate,sub_add_cancel]
    exact (u.width a).2
  intro b c _ i k y t
  obtain ⟨b₁,i₁,eq₁⟩ := m.rim_at inj y
  obtain ⟨b₂,i₂,eq₂⟩ := m.rim_at inj t
  rw [eq₁,eq₂]
  exact (fit _ _ ep _ _ _ _).le.trans (pow_le_pow_left₀ l.le cmp 2)

end VertexDecision.Cap.Pins.Parameters
