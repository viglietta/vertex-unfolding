import VertexDecision.UniversalProngTilt
import VertexDecision.UniversalSpliceMotion

noncomputable section
namespace VertexDecision.Universal.Prong
open Flare Trace.Build Tilt
open Trace hiding pin
open Ten.World (Pose)
open Fabric.Tines (point shape pin outline)
open Lock.Plate (StrictSide)
open scoped Classical
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {T : Pose} {r : ℝ} {L : ℚ} {p q : Pt}

open Ten.Fork (tile)
variable {s w : ℝ} {c : V2 → ℝ} {f : V2 → P2}

theorem canopy (T : Pose) (big : 40000 ≤ r) :
    StrictSide (shape T r) (point T r 6) (point T r 7) ∨
    StrictSide (shape T r) (point T r 7) (point T r 6) := by
  by_cases d : 0 < Lock.det T.u T.v
  · left
    rintro _ ⟨j,rfl⟩
    by_cases a : 6 = j
    · exact .inl (congrArg _ a.symm)
    by_cases b : 7 = j
    · exact .inr (.inl (congrArg _ b.symm))
    exact .inr (.inr ((Fabric.Tines.strict T big 6 j a b).1 d))
  right
  rintro _ ⟨j,rfl⟩
  by_cases a : 6 = j
  · exact .inr (.inl (congrArg _ a.symm))
  by_cases b : 7 = j
  · exact .inl (congrArg _ b.symm)
  exact .inr (.inr ((Fabric.Tines.strict T big 6 j a b).2 d))

theorem representation (big : 40000 ≤ r) (pos : 0 < s)
    (a : PatternFit (outline T r) s w c f) :
    ∃ (Y : Pose) (k : ℝ), 0 < k ∧ ∀ i, real2 (f (point T r i)) = k • Y.view (tile r i) := by
  obtain ⟨X,x⟩ := Decor.onScale (g:=real2 ∘ f) (Fabric.Tines.perimeter T big)
    (Real.sqrt_pos.mpr pos) (by rw [Real.sq_sqrt pos.le]; exact a.lengths)
  rw [Fabric.Tines.corners] at x
  refine ⟨compose X T 0 (1/10),Real.sqrt s * (1/10),by positivity,fun i => ?_⟩
  change (real2 ∘ f) _ = _
  rw [x _ (Set.mem_range_self i),point,compose_view _ _ _ _ _ (by norm_num),mul_smul]

theorem excludes_arm (big : 40000 ≤ r) (pos : 0 < s)
    (a : PatternFit (outline T r) s w c f)
    (own : c (point T r 6) ≤ w ∨ c (point T r 7) ≤ w) (b : Bool) :
    ∃ x ∈ Lock.Plate.corners (outline T r),
      (real2 (f x)).1 < (real2 (f (point T r (pin (some b))))).1 := by
  obtain ⟨Y,k,hk,eq⟩ := representation big pos a
  have v := a.width.2 Y.v Y.axes.second
  have z := a.span
  rw [Fabric.Tines.corners] at v z ⊢
  have d : |(real2 (f (point T r 6))).1-(real2 (f (point T r 7))).1| < w := by
    have o : min (c (point T r 6)) (c (point T r 7)) ≤ w := min_le_iff.mpr own
    rcases canopy T big with h|h
    · exact (z _ (Set.mem_range_self 6) _ (Set.mem_range_self 7) h).trans_le o
    rw [abs_sub_comm]
    rw [min_comm] at o
    exact (z _ (Set.mem_range_self 7) _ (Set.mem_range_self 6) h).trans_le o
  obtain ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,_,⟨_,⟨j,rfl⟩,rfl⟩,p⟩ := v
  have bound : w < k * 11 := by
    simp only [Function.comp_apply,eq] at p
    refine p.trans_le ?_
    rw [← smul_sub,show ∀ z : V2, dot2 Y.v (k • z) = k * dot2 Y.v z by
      intro t; simp [dot2]; ring]
    exact mul_le_mul_of_nonneg_left (transverse Y i j big) hk.le
  by_contra! bad
  have left (l : Fin 10) :
      (Y.view (tile r (pin (some b)))).1 ≤ (Y.view (tile r l)).1 := by
    have u := bad _ (Set.mem_range_self l)
    simp only [eq,Prod.smul_fst,smul_eq_mul] at u
    exact le_of_mul_le_mul_left u hk
  have bad' : 11 < |(Y.view (tile r 6)).1 - (Y.view (tile r 7)).1| :=
    sideways (Ten.Fork.scaled (by linarith : 10000 ≤ r)) Y b left
  simp only [eq,Prod.smul_fst,smul_eq_mul,← mul_sub,abs_mul,abs_of_pos hk] at d
  exact lt_asymm (d.trans bound) (mul_lt_mul_of_pos_left bad' hk)

theorem stem_only (big : 40000 ≤ r) (pos : 0 < s)
    (a : PatternFit (outline T r) s w c f)
    (own : ∀ x ∈ Lock.Plate.corners (outline T r), c x ≤ w)
    (j : Option Bool) (e : Ahead (outline T r) f (point T r (pin j))) : j = none := by
  cases j with
  | none => rfl
  | some b =>
    obtain ⟨x,hx,m⟩ := excludes_arm big pos a
      (.inl (own _ (by rw [Fabric.Tines.corners]; exact Set.mem_range_self 6))) b
    exact (lt_asymm m (e x hx (by rintro rfl; exact lt_irrefl _ m))).elim

end VertexDecision.Universal.Prong

