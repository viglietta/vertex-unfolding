import VertexDecision.MarkSlots

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology
open VertexDecision.Transverse
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] (D : A.Parameters)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
variable {j : A.Tile} {sel : Nonroot j → Fin 3}

variable {D X pos} {S : A.Design sel} {δ : ℝ → ℝ} {w : U → ℝ} {ε h ν depth d r : ℝ}

theorem keep_gap {I : Type} {F : Filter I} {x y : I → ℝ} {a b : ℝ}
    (u : Tendsto x F (𝓝 a)) (v : Tendsto y F (𝓝 b)) (t : a ≠ b) :
    ∀ᶠ i in F, x i ≠ y i :=
  ((u.sub v).eventually_ne (sub_ne_zero.mpr t)).mono fun _ k e => k (sub_eq_zero.mpr e)

theorem from_right : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

structure DistinctMark (S : A.Design sel) (h ν : ℝ) (D : A.Parameters)
    (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3) : Prop where
  marks : ∀ c, Function.Injective (fun m =>
    ((D.facePlan X pos (fun _ => 1) S h ν 0 0 originLift c).mark m).1)
  separate : ∀ c m i, ((D.facePlan X pos (fun _ => 1) S h ν 0 0 originLift c).mark m).1 ≠
    ((D.facePlan X pos (fun _ => 1) S h ν 0 0 originLift c).raw 0 (.inl i)).1

theorem Prepared.base_clear (f : D.Prepared X pos S) : D.DistinctMark S 0 0 X pos := by
  have e (m c) : ((D.facePlan X pos (fun _ => 1) S 0 0 0 0 originLift c).mark m).1 =
      (D.focus X pos S (.inr (m,c))).1 := by rw [Parameters.focus,reference_mark]; rfl
  refine ⟨?_,?_⟩
  · intro c m n eq
    by_contra ne
    have full : (Sum.inr (m,c) : A.Bank sel) ≠ .inr (n,c) := by simp [ne]
    rcases f.focus _ _ full with h|⟨⟨_,_,h⟩,_⟩
    · rw [← e,← e] at h
      exact h eq
    cases h
  intro c m i h
  rw [e] at h
  apply f.different m c
  rw [h]
  have mem (a) : (D.platform X pos (fun _ => 1) S 0 0 0 0 a).1 ∈ D.coords X pos S.center := by
    rw [show (D.platform X pos (fun _ => 1) S 0 0 0 0 a).1 =
      (D.collapsed X pos S.center a).1 from congrArg Prod.fst (D.collapsed_plan X pos S a)]
    rcases a with v|⟨_,o⟩
    · exact .inr ⟨v,rfl⟩
    exact D.old_mem X pos S.center o
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> exact mem _

theorem DistinctMark.persist {I : Type} {F : Filter I} {h' ν' : I → ℝ}
    (a : D.DistinctMark S h ν X pos) (t : Tendsto h' F (𝓝 h)) (v : Tendsto ν' F (𝓝 ν)) :
    ∀ᶠ i in F, D.DistinctMark S (h' i) (ν' i) X pos := by
  let R (h ν : ℝ) (c : Ordinary A.WallIndex sel) :=
    D.facePlan X pos (fun _ => 1) S h ν 0 0 originLift c
  have l (c k) : Tendsto (fun i => ((R (h' i) (ν' i) c).raw 0 k).1) F
      (𝓝 (((R h ν c).raw 0 k).1)) := by
    have s := (variation_fixed D X pos (fun _ => 1) 0 t v (tendsto_const_nhds (x := 0))
      (tendsto_const_nhds (x := 0))).design S originLift c
    exact (s.raw tendsto_const_nhds k).fst_nhds
  have s₁ : ∀ᶠ i in F, ∀ c m n, m ≠ n →
      ((R (h' i) (ν' i) c).mark m).1 ≠ ((R (h' i) (ν' i) c).mark n).1 := by
    refine eventually_all.mpr fun c => eventually_all.mpr fun m => eventually_all.mpr fun n => ?_
    by_cases e : m ≠ n
    · exact (keep_gap (l c (.inr m)) (l c (.inr n)) ((a.marks c).ne e)).mono fun _ k _ => k
    exact Eventually.of_forall fun _ h => (e h).elim
  have s₂ : ∀ᶠ i in F, ∀ c m j, ((R (h' i) (ν' i) c).mark m).1 ≠
      ((R (h' i) (ν' i) c).raw 0 (.inl j)).1 :=
    eventually_all.mpr fun c => eventually_all.mpr fun m => eventually_all.mpr fun j =>
      keep_gap (l c (.inr m)) (l c (.inl j)) (a.separate c m j)
  filter_upwards [s₁,s₂] with i k m
  exact ⟨fun c _ _ eq => by_contra fun e => k c _ _ e eq,m⟩

theorem Prepared.mark_clear (f : D.Prepared X pos S) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ ν : ℝ in 𝓝[>] 0, D.DistinctMark S h ν X pos := by
  filter_upwards [f.base_clear.persist from_right tendsto_const_nhds] with h a
  exact a.persist tendsto_const_nhds from_right


end VertexDecision.Cap.Pins.Parameters
