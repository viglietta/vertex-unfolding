import VertexDecision.CoreProjection
import VertexDecision.WallClear

noncomputable section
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

def garden (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (h r d : ℝ) : A.Yard → V3
  | .inl b => pos d b
  | .inr (.inl i) => realize (δ d) D.H (D.low X pos d i)
  | .inr (.inr (i,b,k)) => D.post X pos δ h r d (A.plates.mark.symm i) b k

variable (g : D.Built X pos δ w ε) (k : D.Aligned X pos ε d) (u : A.Upright (X d) (pos d) (δ d) w)
variable (m : D.Attached X pos δ h r d v)
variable (cl : A.Cluster (D.yard X pos h r d))
local notation "F" => D.frame X pos d
local notation "Z" => D.garden X pos δ h r d
local notation "W" => faceWall order (pos d) v C
local notation "Y" => D.yard X pos h r d

omit [Fintype R] [Fintype K] [Fintype U] in
include u in
theorem recover_garden (i) : recover (δ d) (Z i) = Y i := by
  rcases i with b|j|⟨j,b,z⟩
  · have a : Separation.xy (pos d b) = squeeze (δ d) (X d b) :=
      Prod.ext (u.scale b).1 (u.scale b).2
    change squeeze (δ d)⁻¹ (Separation.xy (pos d b)) = X d b
    rw [a,unsqueeze u.positive]
  · exact unsqueeze u.positive _
  · change recover _ (D.post X pos δ h r d (A.plates.mark.symm j) b z) = _
    unfold post WallLine.Frame.position
    rw [show ∀ H x, recover (δ d) (realize (δ d) H x) = x from
      fun H x => unsqueeze u.positive x]
    unfold frame walls
    rw [Equiv.apply_symm_apply]
    rfl

include m in
theorem Attached.wall_map (j : Option A.WallIndex) (x : V3) (a : W j x) :
    ∃ i ∈ A.region (.inr (A.plates.mark j)), Z i = x := by
  rw [m.actual] at a
  rcases a with rfl|rfl|rfl|rfl|⟨b,p,i,_,rfl⟩
  · exact ⟨_,.inl rfl,rfl⟩
  · refine ⟨_,.inr (.inl rfl),?_⟩
    change pos d (A.plates.ground (A.plates.march (A.plates.mark j))) = _
    rw [← A.plates.marked]
    rfl
  · exact ⟨_,.inr (.inr (.inl rfl)),rfl⟩
  · exact ⟨_,.inr (.inr (.inr (.inl rfl))),rfl⟩
  · refine ⟨_,.inr (.inr (.inr (.inr ⟨b,i,rfl⟩))),?_⟩
    change D.post X pos δ h r d (A.plates.mark.symm (A.plates.mark j)) b i = _
    rw [Equiv.symm_apply_apply]

include g k u m

theorem Attached.zero (j : Option A.WallIndex) (x : V3) (a : W j x) :
    ((F j).level (δ d)).atPt x = 0 := by
  obtain ⟨z,_,rfl⟩ := (m.frame g k u j x).mp a
  exact (F j).zero_level _ _

theorem Attached.flat (j : Option A.WallIndex) :
    Separation.FlatFace {x | W j x} := by
  apply ((g.rising k).1.positive j).flat u.positive
  intro x a
  obtain ⟨z,_,e⟩ := (m.frame g k u j x).mp a
  exact ⟨z,e⟩

omit m u [Fintype K] [Fintype U] in
theorem vertical (j : Option A.WallIndex) (p : 0 < δ d) :
    ((F j).level (δ d)).c ≠ 0 :=
  (mul_pos p ((g.rising k).1.positive j)).ne'

include cl

theorem Attached.wall_wall (j l : Option A.WallIndex) : Joint (W j) (W l) := by
  by_cases e : j=l
  · subst l
    exact Joint.refl _
  exact Slice.lifted (recover_garden u) (m.wall_map j) (m.wall_map l)
    (cl.split _ _ (fun a => e (A.plates.mark.injective (Sum.inr.inj a))))
      u.positive _ (vertical g k j u.positive) (m.zero g k u j)

theorem Attached.wall_plate (j : Option A.WallIndex) (a : U) :
    Joint (W j) (A.baseFace (pos d) a) := by
  refine Slice.lifted (recover_garden u) (m.wall_map j) ?_
    (cl.split (.inr (A.plates.mark j)) (.inl a) (by simp)) u.positive _ (vertical g k j u.positive) (m.zero g k u j)
  rintro _ ⟨b,hb,rfl⟩
  exact ⟨_,⟨b,hb,rfl⟩,rfl⟩

omit g k in
theorem Attached.low_touches (j : Option A.WallIndex) (i : Belt R)
    (t : Hull (W j) (realize (δ d) D.H (D.low X pos d i))) :
    W j (realize (δ d) D.H (D.low X pos d i)) := by
  by_cases e : A.plates.mark j = i
  · exact (m.actual _ _).mpr (.inr (.inr (.inl (by rw [e]))))
  exact Slice.singleton (recover_garden u) (m.wall_map j)
    (cl.split _ (.inr i) (fun t => e (Sum.inr.inj t)))
    (show Yard.low A i ∈ A.region (.inr i) from .inr (.inr (.inl rfl))) t

omit g k m cl [Fintype R] [Fintype K] [Fintype U] in
theorem plate_plate (a b : U) : Joint (A.baseFace (pos d) a) (A.baseFace (pos d) b) := by
  by_cases n : a=b
  · subst b
    exact Joint.refl _
  obtain ⟨p,c,l,r⟩ := u.separate a b n
  let form : Form := ⟨p.1,p.2/(δ d),0,-c⟩
  have eval (i) : form.atPt (pos d i) = dot2 p (X d i) - c := by
    simp only [form,Form.atPt,(u.scale i).1,(u.scale i).2,dot2]
    field_simp [u.positive.ne']
    ring
  intro x e t
  refine common_hull ⟨form,?_,?_⟩ (fun _ q z => ⟨q,z⟩) e t
  · rintro _ ⟨i,h,rfl⟩
    rw [eval]
    exact ⟨(l i h).1,fun eq => ⟨i,(l i h).2 (sub_eq_zero.mp eq),rfl⟩⟩
  · rintro _ ⟨i,h,rfl⟩
    rw [eval]
    exact (r i h).1

end VertexDecision.Cap.Pins.Parameters
