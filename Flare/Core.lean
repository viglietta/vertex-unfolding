import Flare.Layout
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation

namespace Flare.Layout

open Relation
noncomputable section

variable {C D S : Type} {face : Face C D S → V3 → Prop} (L : Layout face)

def step (x y : C) : Prop := L.joint (.inl x) (.inl y)

def linked := ReflTransGen L.step

def rep (x : C) := Classical.choose (show ∃ y, L.linked x y from ⟨x, .refl⟩)

theorem rep_linked (x : C) : L.linked x (L.rep x) :=
  Classical.choose_spec (show ∃ y, L.linked x y from ⟨x, .refl⟩)

theorem linked_rev {x y : C} (p : L.linked x y) : L.linked y x := by
  unfold linked at *
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.head (L.reverse e)

private theorem choose_eq {P Q : C → Prop} (eq : P = Q) (a : ∃ x, P x) (b : ∃ x, Q x) :
    Classical.choose a = Classical.choose b := by
  subst Q
  rfl

theorem rep_eq {x y : C} (h : L.step x y) : L.rep x = L.rep y := by
  have xy : ReflTransGen L.step x y := .single h
  have yx : ReflTransGen L.step y x := L.linked_rev xy
  apply choose_eq
  funext c
  exact propext ⟨fun p => yx.trans p, fun p => xy.trans p⟩

private def Box (x y : V2) (d : ℝ) : Prop :=
  |x.1 - y.1| ≤ d ∧ |x.2 - y.2| ≤ d

private theorem Box.add {x y z : V2} {a b : ℝ} (h : Box x y a) (k : Box y z b) :
    Box x z (a + b) :=
  ⟨(abs_sub_le _ y.1 _).trans (add_le_add h.1 k.1),
   (abs_sub_le _ y.2 _).trans (add_le_add h.2 k.2)⟩

private theorem Box.mono {x y : V2} {a b : ℝ} (h : Box x y a) (ab : a ≤ b) :
    Box x y b := ⟨h.1.trans ab, h.2.trans ab⟩

private theorem sq2_sub (x y : V2) :
    sq2 (x - y) = (x.1 - y.1)^2 + (x.2 - y.2)^2 := by
  simp [sq2, dot2, pow_two]

private theorem Box.out {x y : V2} {d : ℝ} (h : Box x y d) :
    sq2 (x - y) ≤ (2 * d)^2 := by
  have s := abs_le.mp h.1
  have t := abs_le.mp h.2
  rw [sq2_sub]
  nlinarith only [sq_le_sq' s.1 s.2, sq_le_sq' t.1 t.2, sq_nonneg d]

variable [Fintype C]

private theorem within (H : Bounds face) {c : C} {p q : V3}
    (hp : face (.inl c) p) (hq : face (.inl c) q) :
    Box (L.atPt (.inl c) p) (L.atPt (.inl c) q) H.diameter := by
  have h := (L.rigid _ _ _ hp hq).le.trans (H.small c p q hp hq)
  rw [sq2_sub] at h
  exact ⟨abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans h) H.pos.le,
    abs_le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans h) H.pos.le⟩

private theorem trace (H : Bounds face) {a b : C} (path : L.linked a b)
    {p : V3} (hp : face (.inl a) p) :
    ∃ s : Finset C, b ∈ s ∧ ∀ c ∈ s, ∀ v, face (.inl c) v →
      Box (L.atPt (.inl c) v) (L.atPt (.inl a) p) (s.card * H.diameter) := by
  classical
  unfold linked at path
  induction path with
  | refl =>
    refine ⟨{a}, Finset.mem_singleton_self _, ?_⟩
    intro c hc v hv
    obtain rfl := Finset.mem_singleton.mp hc
    simpa using L.within H hv hp
  | @tail x y _ e ih =>
    obtain ⟨s, xmem, bound⟩ := ih
    by_cases seen : y ∈ s
    · exact ⟨s, seen, bound⟩
    obtain ⟨q, hx, hy, same⟩ := e
    refine ⟨insert y s, Finset.mem_insert_self _ _, ?_⟩
    intro c hc v hv
    rw [Finset.card_insert_of_notMem seen, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rcases Finset.mem_insert.mp hc with rfl | old
    · have prev := bound x xmem q hx
      rw [same] at prev
      rw [add_comm]
      exact (L.within H hv hy).add prev
    · exact (bound _ old v hv).mono (le_add_of_nonneg_right H.pos.le)

theorem group_bound (H : Bounds face) {a b : C} (path : L.linked a b)
    {p q : V3} (hp : face (.inl a) p) (hq : face (.inl b) q) :
    sq2 (L.atPt (.inl b) q - L.atPt (.inl a) p) ≤ H.radius^2 := by
  obtain ⟨s, hb, bound⟩ := L.trace H path hp
  have cnt : (s.card : ℝ) ≤ Fintype.card C := Nat.cast_le.mpr (Finset.card_le_univ s)
  have h := mul_le_mul_of_nonneg_right cnt H.pos.le
  have big := H.big
  rw [mul_assoc] at big
  have r := (mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 by norm_num)).trans big
  have pos : 0 ≤ 2 * (s.card * H.diameter) :=
    mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) H.pos.le)
  exact (bound b hb q hq).out.trans ((sq_le_sq₀ pos (pos.trans r)).mpr r)

end
end Flare.Layout
