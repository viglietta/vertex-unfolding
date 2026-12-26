import VertexDecision.WallFans

noncomputable section
namespace VertexDecision.Slice
open Flare Flare.Plane Cell

structure Outside (a b : V2) (M : Set V2) (x : V2) : Prop where
  side : turn a b x < 0
  test : ∀ n : V2, ∀ c : ℝ, c ≤ dot2 n a → c ≤ dot2 n b →
    (c < dot2 n a ∨ c < dot2 n b) → (∀ y ∈ M, c < dot2 n y) → c < dot2 n x

variable {a b u x : V2} {M : Set V2}

def Hood (a b u : V2) (M : Set V2) := ({a,b,u} : Set V2) ∪ M

structure View (a b u : V2) (M : Set V2) : Prop where
  apex : 0 < turn a b u
  left : ∀ y ∈ M, 0 < turn u a y
  right : ∀ y ∈ M, 0 < turn b u y

namespace View
variable (p : View a b u M)
include p

theorem left_test (h : x ∈ convexHull ℝ (Hood a b u M)) :
    0 ≤ turn u a x ∧ (turn u a x = 0 → x ∈ convexHull ℝ ({a,u} : Set V2)) := by
  apply high _ (through _ _) _ _ _ h
  rintro y (e|e)
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at e
    rcases e with eq|eq|eq <;> subst y
    · exact ⟨(finish _ _).ge,fun _ => by simp⟩
    · have t : 0 < turn u a b := by rw [rotate]; exact p.apex
      exact ⟨t.le,fun k => (t.ne' k).elim⟩
    · exact ⟨(start _ _).ge,fun _ => by simp⟩
  exact ⟨(p.left y e).le,fun k => ((p.left y e).ne' k).elim⟩

theorem right_test (h : x ∈ convexHull ℝ (Hood a b u M)) :
    0 ≤ turn b u x ∧ (turn b u x = 0 → x ∈ convexHull ℝ ({b,u} : Set V2)) := by
  apply high _ (through _ _) _ _ _ h
  rintro y (e|e)
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at e
    rcases e with eq|eq|eq <;> subst y
    · have t : 0 < turn b u a := by rw [← rotate]; exact p.apex
      exact ⟨t.le,fun k => (t.ne' k).elim⟩
    · exact ⟨(start _ _).ge,fun _ => by simp⟩
    · exact ⟨(finish _ _).ge,fun _ => by simp⟩
  exact ⟨(p.right y e).le,fun k => ((p.right y e).ne' k).elim⟩

theorem low (h : x ∈ convexHull ℝ ({a,b,u} : Set V2)) : 0 ≤ turn a b x := by
  apply (high _ (through _ _) _ Set.univ _ h).1
  intro y e
  refine ⟨?_,fun _ => Set.mem_univ _⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at e
  rcases e with eq|eq|eq <;> subst y
  · exact (start _ _).ge
  · exact (finish _ _).ge
  · exact p.apex.le

theorem split (h : x ∈ convexHull ℝ (Hood a b u M)) :
    x ∈ convexHull ℝ ({a,b,u} : Set V2) ∨ Outside a b M x := by
  have l := p.left_test h
  have r := p.right_test h
  rcases lt_or_ge (turn a b x) 0 with side|pos
  · right
    have lk : 0 < turn u a x := lt_of_le_of_ne l.1 (fun e => side.not_ge (p.low
      (convexHull_mono (by intro y g; simp at g ⊢; tauto) (l.2 e.symm))))
    have rk : 0 < turn b u x := lt_of_le_of_ne r.1 (fun e => side.not_ge (p.low
      (convexHull_mono (by intro y g; simp at g ⊢; tauto) (r.2 e.symm))))
    refine ⟨side,?_⟩
    intro n c ll rr z mouth
    by_cases k : c ≤ dot2 n u
    · have test : 0 ≤ dot2 n x - c ∧
          (dot2 n x - c = 0 → x ∈ convexHull ℝ ({a,b,u} : Set V2)) := by
        apply high _ (linear n c) _ _ _ h
        rintro y (e|e)
        · refine ⟨?_,fun _ => e⟩
          simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at e
          rcases e with eq|eq|eq <;> subst y <;> exact sub_nonneg.mpr (by assumption)
        exact ⟨(sub_pos.mpr (mouth y e)).le,fun q => ((sub_pos.mpr (mouth y e)).ne' q).elim⟩
      exact sub_pos.mp (lt_of_le_of_ne test.1 (fun q => side.not_ge (p.low (test.2 q.symm))))
    have id : (dot2 n x - c) * turn a b u =
        (dot2 n a - c) * turn b u x + (dot2 n b - c) * turn u a x +
          (dot2 n u - c) * turn a b x := by
      simp [dot2,turn,det]; ring
    apply sub_pos.mp
    apply pos_of_mul_pos_left _ p.apex.le
    rw [id]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg (sub_nonneg.mpr ll) rk.le) (mul_nonneg (sub_nonneg.mpr rr) lk.le))
      (mul_pos_of_neg_of_neg (sub_neg.mpr (lt_of_not_ge k)) side)
  · exact .inl (expand3 p.apex pos r.1 l.1)

end View

theorem Outside.neg {n : V2} {c : ℝ} (o : Outside a b M x)
    (p : dot2 n a ≤ c) (q : dot2 n b ≤ c) (s : dot2 n a < c ∨ dot2 n b < c)
    (w : ∀ y ∈ M, dot2 n y < c) : dot2 n x < c := by
  have e (y : V2) : dot2 (-n) y = -dot2 n y := by simp [dot2]; ring
  have h := o.test (-n) (-c) (by rw [e]; exact neg_le_neg p) (by rw [e]; exact neg_le_neg q)
    (by rw [e,e];exact s.imp (fun y => neg_lt_neg y) (fun y => neg_lt_neg y))
    (by intro y m;rw [e]; exact neg_lt_neg (w y m))
  rw [e] at h
  exact neg_lt_neg_iff.mp h

end VertexDecision.Slice
