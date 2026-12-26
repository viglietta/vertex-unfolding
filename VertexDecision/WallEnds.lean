import VertexDecision.WestLaunch
import VertexDecision.LowerLabels

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Patch Plane Plates WallLine Outline Filter _root_.Topology DiskSection Branches
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
variable {δ : ℝ → ℝ} {w : U → ℝ} {ε h r d : ℝ}

set_option synthInstance.maxSize 16384

variable {v : Apex A} {T : A.Tile} {sel : Nonroot T → Fin 3}
variable {order : Ordinary A.WallIndex sel → Bool} {C : Cladding A.WallIndex sel}
variable [Fintype K] [Fintype U]


def tipIndex {P : Type} (b : Bool) (_ : P) : Fin 3 := if b then 2 else 0

theorem tip_edge {P : Type} (b : Bool) (p : P) : tipIndex b p ≠ 1 := by cases b <;> norm_num [tipIndex]

variable (order C) (which : Ordinary A.WallIndex sel → Row → Bool → Bool)

def armPin (z : A.Bottom → V3) (v : Apex A) :=
  A.plan.pin A.plates.special sel order (assign z v C) tipIndex which

variable {order C which}

omit [Fintype K] [Fintype U] in
theorem Attached.peg (m : D.Attached X pos δ h r d v) (p : A.WallIndex) (b : Bool) :
    armPin order C which (pos d) v (Cap.along (Cap.second p),b) =
      D.post X pos δ h r d (host A.plates.special b p) b b := by
  unfold armPin Outline.pin
  rw [A.plan.wall_vertex]
  change topPos v C (corner (Cap.S b p (if b then 2 else 0))) = _
  rw [on_corner,m.post]

theorem split_face (b : Bool) :
    Branches.initial (joined order (pos d) v C) (splitEdge A.plates.special sel) (.inr b) =
      faceWall order (pos d) v C (host A.plates.special b A.plates.special) := by
  cases b <;> simp [Branches.initial,faceWall,host,wallIndex,exchange,splitEdge,
    Shell.firstWall,Shell.filler]

theorem other_face {p : A.WallIndex} (a : p ≠ A.plates.special) :
    joined order (pos d) v C (Shell.filler (Cap.along (Cap.second p))) =
      faceWall order (pos d) v C (some p) := by
  simp [faceWall,wallIndex,exchange,Equiv.swap_apply_def,a,Shell.filler]

variable (g : D.Built X pos δ w ε) (k : D.Aligned X pos ε d) (u : A.Upright (X d) (pos d) (δ d) w)
    (m : D.Attached X pos δ h r d v)
    (safe : ∀ j, WallLine.Safe (D.frame X pos d j) (δ d) (D.rate j) h r ε)
include g k u m safe

theorem Attached.ordinary {η : ℝ} (n : 32*ε ≤ η)
    (p : A.WallIndex) (a : p ≠ A.plates.special)
    (fin : FiniteFace (joined order (pos d) v C (Shell.filler (Cap.along (Cap.second p))))) :
    CopyAt η (joined order (pos d) v C (Shell.filler (Cap.along (Cap.second p))))
      (armPin order C which (pos d) v (Cap.along (Cap.second p),false))
      (armPin order C which (pos d) v (Cap.along (Cap.second p),true)) := by
  rw [other_face a] at fin ⊢
  rw [m.peg,m.peg]
  have y (b : Bool) : host A.plates.special b p = some p := by simp [host,a]
  rw [y,y]
  exact (safe (some p)).ordinary n fin (fun b => m.station _ b (y b))
    (m.profile g k u _ (safe _).small)

theorem Attached.wing {B : ℝ} (b : 1 ≤ B) (l : h ≤ 1/2)
    (tall : 4*(B+1) ≤ D.H - (pos d (A.point A.root)).2.2)
    (i : Bool) (o : V2) :
    ∃ f, Wing (Branches.initial (joined order (pos d) v C) (splitEdge A.plates.special sel) (.inr i))
      (pos d (A.point A.root))
      (armPin order C which (pos d) v (splitEdge A.plates.special sel,i)) i o B f := by
  rw [split_face,splitEdge,m.peg]
  let j := host A.plates.special i A.plates.special
  have e : pair A j := by cases i <;> simp [pair,j,host]
  have top : faceWall order (pos d) v C j (D.post X pos δ h r d j i i) :=
    (m.actual _ _).mpr (.inr (.inr (.inr (.inr ⟨i,A.plates.special,i,rfl,rfl⟩))))
  obtain ⟨y,z,foot,p⟩ := m.special (order := order) (C := C) g k u j e (safe j).small
  have height : 4*(B+1) ≤ (D.floorPoint X pos d j j).2 := by
    change 4*(B+1) ≤ D.H - (pos d (A.foundation.floor j)).2.2
    rwa [(fixed e).1]
  rw [← y] at foot ⊢
  refine (safe j).wing (k.short (safe j).near g.positive e) l z b height i o foot top ?_
  intro x hx
  obtain ⟨v,rfl|t,q⟩ := p x hx
  · exact .inl q.symm
  · exact .inr ⟨v,t,q⟩

end VertexDecision.Cap.Pins.Parameters
