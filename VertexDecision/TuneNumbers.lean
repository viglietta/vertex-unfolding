import VertexDecision.TargetCost
import VertexDecision.Tuning

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plates Outline DiskSection
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] {n : ℕ}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3} {δ : ℝ → ℝ}
variable {w : U → ℝ} {B M L ρ : ℝ} {j : A.Tile} {sel : Nonroot j → Fin 3}

private theorem normalize_card {I : Type} {i l : Fintype I} :
    @Fintype.card I i = @Fintype.card I l := by rw [Subsingleton.elim i l]

private theorem core_size {T P : Type} [Fintype T] [Fintype P] {r : T}
    (sel : Nonroot r → Fin 3) (a : Fintype.card T + 2 = Fintype.card (Option P))
    (m : ℕ) (c : Fintype.card T + 2 = m*4) :
    Fintype.card (Shell.Core U (SurfaceE P sel)) ≤ Fintype.card U + 212*m := by
  rw [Fintype.card_option] at a
  obtain ⟨_,_,_,d,_⟩ := reduced_cap (P := P) sel a.symm rfl
  have t := card_edge (r := r) (P := P) (C := Ordinary P sel)
  unfold Shell.Core SurfaceE
  rw [Fintype.card_sum,Fintype.card_option,t]
  rw [c] at d
  apply Nat.add_le_add_left
  apply le_trans (le_of_eq normalize_card)
  exact (Nat.le_add_right _ 74).trans (d.le.trans (by omega))

theorem size_bound [Fintype K] (sel : Nonroot j → Fin 3) :
    Fintype.card (Shell.Core U (SurfaceE A.WallIndex sel)) ≤
      Fintype.card U + 212*Fintype.card R := by
  have v := core_size (P := A.WallIndex) (U := U) sel A.tile_count _ A.exposed_count
  exact normalize_card.le.trans v

theorem range_cost [Fintype K] (sel : Nonroot j → Fin 3) (q : SmallRat (n+5) L) :
    SmallRat (n+8+Fintype.card U+212*Fintype.card R)
      (Shell.range U (SurfaceE A.WallIndex sel) (4*L)) := by
  have h := size_bound sel
  have four : SmallRat 2 4 := by norm_num [SmallRat];exact ⟨4,1,by norm_num⟩
  exact ((SmallRat.two.mul (SmallRat.count _)).mul (four.mul q)).mono (by omega)

omit [Fintype U] [Fintype R] in
theorem tall_cost (x : ∀ b, SmallRat2 n (X 0 b)) (z : ∀ b, SmallRat3 n (pos 0 b))
    (radius : SmallRat n B) :
    (∀ b, (pos 0 b).2.2+1 < 2^(n+4)) ∧
      (pos 0 (A.point A.root)).2.2 + 4*(B+1) < 2^(n+4) ∧
      Range A (X 0) (pos 0) (2^(n+4)) (2^(n+5)) := by
  have o : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have h (b) := (le_abs_self _).trans (z b).2.2.le
  have k := (le_abs_self _).trans radius.le
  rw [pow_add,pow_add]
  refine ⟨fun b => by linarith [h b],by linarith [h (A.point A.root)],
    ⟨by rw [abs_of_pos (by positivity)];linarith,fun b => ?_⟩⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · linarith [(x b).1.le]
  · linarith [(x b).2.le]
  · exact (z b).1.le.trans_lt (by linarith)
  · exact (z b).2.1.le.trans_lt (by linarith)
  exact (z b).2.2.le.trans_lt (by linarith)

omit [Fintype U] [Fintype R] in
theorem slack_cost (f : A.UprightFamily X pos δ w) (x : ∀ b, SmallRat2 n (X 0 b))
    (width : ∀ u, SmallRat n (w u)) :
    A.slack (X 0) w (2^(3*n+6):ℝ)⁻¹ := by
  intro v u h
  have e := f.across v u h
  have extra := ((x _).1.sub (x _).1).abs.gap_lt (width u) e
  rw [show n+(n+n+1)+1=3*n+2 by omega] at extra
  have r : 8*(2^(3*n+6):ℝ)⁻¹ < (2^(3*n+2):ℝ)⁻¹ := by
    rw [show 3*n+6 = 3*n+2+4 by omega,pow_add]
    field_simp
    norm_num
  exact lt_of_lt_of_le (add_lt_add_right r _) extra

end VertexDecision.Cap.Pins.Parameters
