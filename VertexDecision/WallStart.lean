import VertexDecision.WallEnds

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


set_option maxHeartbeats 900000

variable {which : Ordinary A.WallIndex sel → Row → Bool → Bool}

theorem Attached.launch {B t M L : ℝ} {R₀ : R → V2}
    (m : D.Attached X pos δ h r d v)
    (g : D.Built X pos δ w ε) (k : D.Aligned X pos ε d) (u : A.Upright (X d) (pos d) (δ d) w)
    (safe : ∀ j, WallLine.Safe (D.frame X pos d j) (δ d) (D.rate j) h r ε)
    (l : h ≤ 1/2) (b : 1 ≤ B) (tall : 4*(B+1) ≤ D.H - (pos d (A.point A.root)).2.2)
    (z : A.Western R₀ B) (cong : A.congruent R₀ (pos d)) (mp : 0 < M)
    (diam : Shell.Clear M L (joined order (pos d) v C)
      (rimPos sel (assign (pos d) v C)) (splitEdge A.plates.special sel))
    (far : 8*(B+L) ≤ t) :
    Starting (splitEdge A.plates.special sel) (joined order (pos d) v C)
      (armPin order C which (pos d) v) t M := by
  have feet := m.wing (C := C) (order := order) (which := which) g k u safe b l tall
  apply z.begin cong (fun i => plate i) (by linarith) diam.positive.le far mp feet
  intro i x e
  obtain ⟨f,t⟩ := feet i 0
  have a := t.foot
  cases i
  · exact diam.small Shell.firstWall _ _ e a
  · exact diam.small (Shell.filler (splitEdge A.plates.special sel)) _ _ e a

omit [Fintype K] [Fintype U] in
theorem tall_limit {B H : ℝ} (f : A.UprightFamily X pos δ w)
    (a : (pos 0 (A.point A.root)).2.2 + 4*(B+1) < H) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, 4*(B+1) ≤ H-(pos d (A.point A.root)).2.2 := by
  have z := ((f.spatial (A.point A.root)).snd.snd.add
    (continuousAt_const (y := 4*(B+1)))).eventually (gt_mem_nhds a)
  apply (z.filter_mono nhdsWithin_le_nhds).mono
  intro d h
  exact le_sub_iff_add_le.mpr ((add_comm _ _).trans_le h.le)

end VertexDecision.Cap.Pins.Parameters
