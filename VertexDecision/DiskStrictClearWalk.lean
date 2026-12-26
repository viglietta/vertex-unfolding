import VertexDecision.DiskStrictClearBlock

noncomputable section
namespace VertexDecision.DiskStrict.Walk
open Flare DiskSection

variable {D : Type} {b : Batch D} {M : ℝ} {d : D} {o : Index} {z : V2}
    (s : Walk b M d o z) {x y : V2}

def other (i : Fin 14 × Bool) :=
  (s.part i.1).rest i.2 ∪ {y | ∃ j, j ≠ i.1 ∧ y ∈ (s.part j).full}

def joint (i : Fin 14 × Bool) (x : V2) :=
  (s.part i.1).Corner b d (label o i) i.2 x

theorem has_joint (i : Fin 14 × Bool) : ∃ x, s.joint i x := (s.fits i.1).corner i.2

theorem columns : StrictMono (fun i => (s.part i).a.1) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have h := (s.part i.castSucc).bounds.width
  rw [s.link i.castSucc i.succ rfl] at h
  exact h

theorem to_right {i j : Fin 14} (h : i < j) :
    (s.part i).c.1 ≤ (s.part j).a.1 := by
  let k : Fin 14 := ⟨i.val+1,by omega⟩
  have le : k ≤ j := h
  rw [s.link i k rfl]
  exact s.columns.monotone le

theorem descending (mp : 0 < M) (tp : 0 < b.t d) :
    StrictMono (fun i => -(s.part i).a.2) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have step := s.fits i.castSucc
  have drop := (step.drops mp tp).2
  rw [step.spans.2.2.2,s.link i.castSucc i.succ rfl] at drop
  exact neg_lt_neg (lt_trans (lt_add_of_pos_right _ (by positivity)) drop)

theorem initial_height (mp : 0 < M) (tp : 0 < b.t d)
    {i : Fin 14 × Bool} (e : i ≠ (0,false)) :
    ((s.part i.1).base i.2).2+1000*M*b.t d < z.2 := by
  rcases i with ⟨i,_|_⟩
  · have hi : (1 : Fin 14) ≤ i := by
      have ne : i ≠ 0 := fun g => e (Prod.ext g rfl)
      omega
    have le := neg_le_neg_iff.mp ((s.descending mp tp).monotone hi)
    have drop := ((s.fits 0).drops mp tp).2
    rw [(s.fits 0).spans.2.2.2,s.link 0 1 rfl,s.first] at drop
    exact (add_le_add_left le _).trans_lt drop
  have bound := neg_le_neg_iff.mp ((s.descending mp tp).monotone (Fin.zero_le i))
  rw [s.first] at bound
  exact ((s.fits i).drops mp tp).2.trans_le bound

structure Safe (s : Walk b M d o z) (i : Fin 14 × Bool) (x : V2) : Prop where
  assigned : s.joint i x
  whole : ∀ y ∈ square (b.t d) x, (s.part i.1).a.1 < y.1 ∧ y.1 < (s.part i.1).c.1
  window : ∀ y ∈ square (b.t d) x,
    ((s.part i.1).base i.2).1 < y.1 ∧ y.1 < ((s.part i.1).last i.2).1
  misses : Disjoint (square (b.t d) x) (s.other i)
  lower : i ≠ (0,false) → ∀ y ∈ square (b.t d) x, y.2 < z.2

theorem safe (big : 10000 ≤ M) (tp : 0 < b.t d) (m : b.MarginAt M d)
    {i : Fin 14 × Bool} (hit : s.joint i x) : s.Safe i x := by
  have mp : 0 < M := by linarith only [big]
  have edge := Piece.Corner.margin hit m
  have l {y : V2} := (s.fits i.1).window (y:=y) mp tp edge
  refine ⟨hit,fun y h => ⟨(l h).1,(l h).2.1⟩,
    fun y h => ⟨(edge.around tp h).1,(edge.around tp h).2.1⟩,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro y a (r|⟨j,ne,h⟩)
    · exact (l a).2.2 r
    rcases ne.lt_or_gt with e|e
    · exact (l a).1.not_ge (((s.part j).bounds.right y h).1.trans (s.to_right e))
    exact (l a).2.1.not_ge ((s.to_right e).trans ((s.part j).bounds.left y h).1)
  intro ne y h
  linarith only [s.initial_height mp tp ne,(edge.around tp h).2.2.2,
    mul_le_mul_of_nonneg_right big tp.le,tp]

variable {s}

theorem Safe.separate {i j : Fin 14 × Bool} (a : s.Safe i x) (c : s.Safe j y) (e : i ≠ j) :
    Disjoint (square (b.t d) x) (square (b.t d) y) := by
  apply Set.disjoint_left.mpr
  intro p h k
  rcases lt_trichotomy i.1 j.1 with l|l|l
  · exact (a.whole p h).2.not_ge ((s.to_right l).trans (c.whole p k).1.le)
  · obtain ⟨i,u⟩ := i
    obtain ⟨j,v⟩ := j
    change i = j at l
    subst j
    have gap := (s.fits i).2.2.2
    have g := gap.start.trans (gap.finish.trans gap.vWest)
    cases u <;> cases v
    · exact e rfl
    · exact (g.trans (c.window p k).1).not_ge (a.window p h).2.le
    · exact (g.trans (a.window p h).1).not_ge (c.window p k).2.le
    · exact e rfl
  exact (c.whole p k).2.not_ge ((s.to_right l).trans (a.whole p h).1.le)

end VertexDecision.DiskStrict.Walk
