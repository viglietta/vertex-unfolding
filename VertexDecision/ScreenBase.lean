import VertexDecision.ScreenPath

noncomputable section
namespace VertexDecision.DiskSection
open Flare Separation

variable {E : Type} [Fintype E] {M H θ : ℝ} {u : E → Fin 3 → V3}

theorem Reference.axis (p : Reference M H θ u) (e : E) :
    Function.Injective (fun i => (u e i).1) := by
  intro i j h
  by_contra n
  have k := (p.shape e).narrow i j n
  have mp : 0 < M := by linarith [p.big]
  have qp : 0 < slots E := by linarith [slots_one E]
  change (u e i).1 = (u e j).1 at h
  rw [h,sub_self,abs_zero] at k
  exact (not_lt.mpr (by positivity)) k

theorem Reference.rim_inj (p : Reference M H θ u) {e f : E} {i j : Fin 3}
    (eq : u e i = u f j) : i = j ∧ e = f := by
  by_cases k : e = f
  · subst f
    exact ⟨p.axis e (congrArg Prod.fst eq),rfl⟩
  rcases p.sorted _ _ k with h|h
  · have a := h i j
    simp only [tiltRows,eq,lt_self_iff_false] at a
  have a := h j i
  simp only [tiltRows,eq,lt_self_iff_false] at a

end VertexDecision.DiskSection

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

theorem scaffold_top (k : D.Aligned X pos ε d) (hp : 0 < h) (x : Node) : (P x).2.2 ≤ D.H+h := by
  rcases x with (i|⟨i,e⟩)|i
  · exact le_add_of_nonneg_right hp.le
  · exact (D.realPoint_high X pos δ S h ν depth d τ (Patch.read e) i).le
  change (pos d i).2.2 ≤ _
  linarith [k.tall i]

theorem platform_top (hp : 0 < h) (i) : (Y i).2.2 ≤ D.H+h := by
  cases i with
  | inl i => exact le_add_of_nonneg_right hp.le
  | inr i => exact (D.ceiling_zero h i).le

theorem scaffold_inj (k : D.Aligned X pos ε d) (u : A.Upright (X d) (pos d) (δ d) w)
    (hp : 0 < h) (o : O) (p : Reference M (D.H+h) θ (rimPos sel P)) :
    Function.Injective P := by
  have different (x : Vertex (Belt R) A.WallIndex sel) (b : A.Bottom) : Y0 x ≠ pos d b := by
    intro eq
    have fac : D.H ≤ (Y0 x).2.2 := by
      rcases x with i|⟨i,e⟩
      · exact le_rfl
      exact (le_add_of_nonneg_right hp.le).trans (p.high e i).ge
    rw [eq] at fac
    linarith [k.tall b]
  have low (x : Belt R) (e : Marker) (i) : Y0 (.inl x) ≠ Y0 (.inr (i,e)) := by
    intro eq
    have e0 : D.H = (rimPos sel P e i).2.2 := congrArg (fun b : V3 => b.2.2) eq
    linarith [p.high e i]
  rintro ((a|⟨i,e⟩)|x) ((b|⟨l,f⟩)|y) eq
  · exact congrArg Sum.inl (congrArg Sum.inl (Sum.inl.inj (o.injective A.complete
      (show Y (.inl a) = Y (.inl b) from eq))))
  · exact (low a f l eq).elim
  · exact (different (.inl a) y eq).elim
  · exact (low b e i eq.symm).elim
  · obtain ⟨rfl,rfl⟩ := p.rim_inj (e := e) (f := f) (i := i) (j := l) eq
    rfl
  · exact (different (.inr (i,e)) y eq).elim
  · exact (different (.inl b) x eq.symm).elim
  · exact (different (.inr (l,f)) x eq.symm).elim
  exact congrArg Sum.inr (ground_inj u eq)

theorem scaffold_reference (a : Reference M (D.H+h) θ
    (Transverse.compress (δ d) (D.H+h) (D.array X pos S h ν depth d))) (τ : A.Lift sel) :
    Reference M (D.H+h) θ (rimPos sel (D.scaffold X pos δ S h ν depth d 0 τ)) := by
  have e : rimPos sel (D.scaffold X pos δ S h ν depth d 0 τ) =
      Transverse.compress (δ d) (D.H+h) (D.array X pos S h ν depth d) := by
    funext a i
    exact D.realPoint_zero X pos δ S h ν depth d τ (Patch.read a) i
  rwa [e]

end VertexDecision.Cap.Pins.Parameters
