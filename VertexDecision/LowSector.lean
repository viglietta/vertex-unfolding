import VertexDecision.BlockFans
import VertexDecision.Compass

noncomputable section
namespace VertexDecision.Slice
open Flare Plane Cell

variable {V : Type} {Y : V → V2} {P Q S T : Set V} {o a b c d : V}

def Axis (Y : V → V2) (S T L : Set V) :=
  ∃ f : V2 → ℝ, Flat f ∧
    (∀ i ∈ S, 0 ≤ f (Y i) ∧ (f (Y i) = 0 → i ∈ L)) ∧
    (∀ i ∈ T, f (Y i) ≤ 0 ∧ (f (Y i) = 0 → i ∈ L))

theorem Axis.rev {L : Set V} (h : Axis Y S T L) : Axis Y T S L := by
  obtain ⟨f,g,l,r⟩ := h
  exact ⟨_,neg g,fun i e => ⟨neg_nonneg.mpr (r _ e).1,fun p => (r _ e).2 (neg_eq_zero.mp p)⟩,
    fun i e => ⟨neg_nonpos.mpr (l _ e).1,fun p => (l _ e).2 (neg_eq_zero.mp p)⟩⟩

theorem Axis.close {L : Set V} (h : Axis Y S T L)
    (ps : P ⊆ S) (qt : Q ⊆ T) {x : V2}
    (p : x ∈ convexHull ℝ (Y '' P)) (q : x ∈ convexHull ℝ (Y '' Q)) :
    x ∈ convexHull ℝ (Y '' (P ∩ L)) := by
  obtain ⟨f,g,l,r⟩ := h
  have hp : 0 ≤ f x ∧ (f x = 0 → x ∈ convexHull ℝ (Y '' (P ∩ L))) := by
    apply high f g _ _ _ p
    rintro _ ⟨i,m,rfl⟩
    exact ⟨(l i (ps m)).1,fun e => ⟨i,⟨m,(l i (ps m)).2 e⟩,rfl⟩⟩
  have hq : 0 ≤ -f x := by
    apply (high _ (neg g) _ Set.univ _ q).1
    rintro _ ⟨i,m,rfl⟩
    exact ⟨neg_nonneg.mpr (r i (qt m)).1,fun _ => Set.mem_univ _⟩
  exact hp.2 (le_antisymm (neg_nonneg.mp hq) hp.1)

structure Separate (Y : V → V2) (S T : Set V) : Prop where
  piece : ∀ {P Q}, P ⊆ S → Q ⊆ T → Meet Y P Q

theorem Axis.meets {L : Set V} (h : Axis Y S T L) (few : Few L) (inj : Set.InjOn Y L) :
    Separate Y S T := by
  constructor
  intro P Q ps qt x p q
  have a := h.close ps qt p q
  have b := h.rev.close qt ps q p
  have k := squeezed few inj Set.inter_subset_right Set.inter_subset_right a b
  exact convexHull_mono (Set.image_mono (show P ∩ L ∩ (Q ∩ L) ⊆ P ∩ Q from
    fun _ i => ⟨i.1.1,i.2.1⟩)) k

theorem Axis.line (h : Axis Y S T {o,a}) (ne : Y o ≠ Y a) : Separate Y S T := by
  apply h.meets
  · intro x hx y hy z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy hz
    grind
  · intro x hx y hy e
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    grind

theorem Separate.symm (h : Separate Y S T) : Separate Y T S := by
  constructor
  intro P Q p q x u v
  rw [Set.inter_comm]
  exact h.piece q p x v u

structure Wedge (Y : V → V2) (o a b : V) (S : Set V) : Prop where
  strict : 0 < turn (Y o) (Y a) (Y b)
  left : ∀ x ∈ S, 0 ≤ turn (Y o) (Y a) (Y x) ∧
    (turn (Y o) (Y a) (Y x) = 0 → x=o ∨ x=a)
  right : ∀ x ∈ S, 0 ≤ turn (Y o) (Y x) (Y b) ∧
    (turn (Y o) (Y x) (Y b) = 0 → x=o ∨ x=b)

theorem rays_along {o p x y z : V2} (s : 0 < turn o x y)
    (l : 0 ≤ turn o x z) (r : 0 ≤ turn o z y) (k : 0 ≤ turn o x p) (m : 0 ≤ turn o y p) :
    0 ≤ turn o z p ∧ (turn o z p = 0 → (turn o z y = 0 ∨ turn o x p = 0) ∧
      (turn o x z = 0 ∨ turn o y p = 0)) := by
  have eq : turn o z p * turn o x y = turn o z y * turn o x p + turn o x z * turn o y p := by
    simp [turn,det]
    ring
  have a := mul_nonneg r k
  have b := mul_nonneg l m
  refine ⟨nonneg_of_mul_nonneg_left (by rw [eq]; exact add_nonneg a b) s,?_⟩
  intro h
  rw [h,zero_mul] at eq
  exact ⟨mul_eq_zero.mp (by linarith),mul_eq_zero.mp (by linarith)⟩

theorem Wedge.child (h : Wedge Y o a b S) (q : Wedge Y o c d T)
    (l : 0 < turn (Y o) (Y c) (Y a)) (r : d=a ∨ 0 < turn (Y o) (Y d) (Y a)) :
    Separate Y S T := by
  have m : 0 ≤ turn (Y o) (Y d) (Y a) := r.elim (fun e => by rw [e,finish]) LT.lt.le
  have cut : Axis Y S T {o,a} := by
    refine ⟨_,through (Y o) (Y a),fun x t => ?_,fun x t => ?_⟩
    · simpa using h.left x t
    · have e := rays_along q.strict (q.left _ t).1 (q.right _ t).1 l.le m
      rw [reverse]
      refine ⟨neg_nonpos.mpr e.1,fun k => ?_⟩
      obtain ⟨i,j⟩ := e.2 (neg_eq_zero.mp k)
      rcases (q.right _ t).2 (i.resolve_right l.ne') with rfl|rfl
      · simp
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr
          (r.resolve_right (not_lt.mpr (j.resolve_left q.strict.ne').le)))
  exact cut.line (Compass.right_ne l)

theorem Wedge.front {u : V2} (p : Wedge Y o a b S)
    (l : 0 < turn (Y o) u (Y a)) (r : 0 < turn (Y o) u (Y b))
    (x : V) (h : x ∈ S) :
    0 ≤ turn (Y o) u (Y x) ∧ (turn (Y o) u (Y x) = 0 → x=o) := by
  have e : turn (Y o) u (Y x) * turn (Y o) (Y a) (Y b) =
      turn (Y o) (Y x) (Y b) * turn (Y o) u (Y a) +
      turn (Y o) (Y a) (Y x) * turn (Y o) u (Y b) := by simp [turn,det]; ring
  have m := mul_nonneg (p.right _ h).1 l.le
  have k := mul_nonneg (p.left _ h).1 r.le
  refine ⟨nonneg_of_mul_nonneg_left (by rw [e]; exact add_nonneg m k) p.strict,?_⟩
  intro z
  rw [z,zero_mul] at e
  have y : turn (Y o) (Y x) (Y b) * turn (Y o) u (Y a) = 0 := by linarith only [e,m,k]
  exact ((p.right _ h).2 ((mul_eq_zero.mp y).resolve_right l.ne')).resolve_right
    (fun g => r.ne' (g ▸ z))

theorem Wedge.parent (h : Wedge Y o a b S) (q : Wedge Y o c d T)
    (l : b=c ∨ 0 < turn (Y o) (Y b) (Y c)) (r : 0 < turn (Y o) (Y b) (Y d)) :
    Separate Y S T := by
  by_cases e : b=c
  · subst c
    exact (q.child h h.strict (.inl rfl)).symm
  have k := l.resolve_left e
  have cut : Axis Y T S {o,b} := by
    refine ⟨_,through (Y o) (Y b),fun x t => ?_,fun x t => ?_⟩
    · obtain ⟨g,p⟩ := q.front k r x t
      exact ⟨g,fun e => by simp [p e]⟩
    · rw [reverse]
      exact ⟨neg_nonpos.mpr (h.right _ t).1,fun e => by simpa using (h.right _ t).2 (neg_eq_zero.mp e)⟩
  exact cut.rev.line (Compass.right_ne h.strict)

end VertexDecision.Slice

namespace VertexDecision.Slice
open Flare Plane Cell
variable {V : Type} {Y : V → V2} {P Q S T : Set V} {o a b c d : V}

theorem excludes {o a b c d : V2} (u : 0 < turn a b c)
    (v : 0 < turn o c d) (g : 0 ≤ turn c d a) (h : 0 ≤ turn c d b) :
    ¬ (0 ≤ turn o a c ∧ turn o b c ≤ 0) := by
  rintro ⟨l,r⟩
  have t := scale c d a b o c
  rw [start,zero_mul] at t
  have i : 0 < turn c d o * turn c a b := by rw [show turn c d o = turn o c d from (rotate o c d).symm,rotate c a b]; exact mul_pos v u
  have j : 0 ≤ turn c d a * turn c b o := by
    rw [rotate c b o,rotate b o c,reverse o b c]
    exact mul_nonneg g (neg_nonneg.mpr r)
  have k : 0 ≤ turn c d b * turn c o a := by rw [rotate c o a]; exact mul_nonneg h l
  linarith only [i,j,k,t]

theorem Wedge.disjoint (p : Wedge Y o a b S) (q : Wedge Y o c d T)
    (u : c=b ∨ 0 < turn (Y a) (Y b) (Y c))
    (v : d=a ∨ 0 < turn (Y a) (Y b) (Y d))
    (i : a=d ∨ 0 < turn (Y c) (Y d) (Y a))
    (j : b=c ∨ 0 < turn (Y c) (Y d) (Y b)) : Separate Y S T := by
  by_cases e : c=b
  · subst c
    exact p.parent q (.inl rfl) q.strict
  by_cases f : d=a
  · subst d
    exact p.child q q.strict (.inl rfl)
  have l := u.resolve_left e
  have r := v.resolve_left f
  have m := i.resolve_left (Ne.symm f)
  have n := j.resolve_left (Ne.symm e)
  have noC := excludes l q.strict m.le n.le
  have noA := excludes m p.strict l.le r.le
  have noD : ¬ (0 ≤ turn (Y o) (Y a) (Y d) ∧ turn (Y o) (Y b) (Y d) ≤ 0) := by
    rintro ⟨x,y⟩
    have t := scale (Y c) (Y d) (Y a) (Y b) (Y o) (Y d)
    rw [finish,zero_mul] at t
    have s : 0 < turn (Y c) (Y d) (Y o) * turn (Y d) (Y a) (Y b) := by
      rw [show turn (Y c) (Y d) (Y o) = turn (Y o) (Y c) (Y d) from (rotate _ _ _).symm,rotate (Y d)]
      exact mul_pos q.strict r
    have h : 0 ≤ turn (Y c) (Y d) (Y a) * turn (Y d) (Y b) (Y o) := by
      rw [rotate (Y d),rotate (Y b),reverse (Y o) (Y b) (Y d)]
      exact mul_nonneg m.le (neg_nonneg.mpr y)
    have k : 0 ≤ turn (Y c) (Y d) (Y b) * turn (Y d) (Y o) (Y a) := by
      rw [rotate (Y d)]
      exact mul_nonneg n.le x
    linarith only [s,h,k,t]
  have noA' : ¬ (turn (Y o) (Y a) (Y c) ≤ 0 ∧ 0 ≤ turn (Y o) (Y a) (Y d)) := by
    rintro ⟨x,y⟩
    apply noA
    rw [reverse (Y o) (Y a) (Y c), reverse (Y o) (Y a) (Y d)]
    exact ⟨neg_nonneg.mpr x,neg_nonpos.mpr y⟩
  by_cases x : turn (Y o) (Y a) (Y c) < 0
  · have y := lt_of_not_ge (fun h => noA' ⟨x.le,h⟩)
    exact p.child q (by rw [reverse]; exact neg_pos.mpr x) (.inr (by rw [reverse]; exact neg_pos.mpr y))
  have xl := le_of_not_gt x
  have z := lt_of_not_ge (fun h => noC ⟨xl,h⟩)
  by_cases t : 0 < turn (Y o) (Y b) (Y d)
  · exact p.parent q (.inr z) t
  have tr := le_of_not_gt t
  have y := lt_of_not_ge (fun h => noD ⟨h,tr⟩)
  let i := Y o + (Y d - Y c)
  have eval (u : V2) : turn (Y o) i u = turn (Y o) u (Y c) - turn (Y o) u (Y d) := by
    simp [i,turn,det]; ring
  have ba : 0 < turn (Y o) i (Y a) := by rw [eval]; exact sub_pos.mpr (y.trans_le xl)
  have bb : 0 < turn (Y o) i (Y b) := by rw [eval]; exact sub_pos.mpr (tr.trans_lt z)
  let j := Y o + (Y c - Y d)
  have rev (u : V2) : turn (Y o) j u = -turn (Y o) i u := by simp [j,i,turn,det]; ring
  have bc : 0 < turn (Y o) j (Y c) := by rw [rev,eval,finish,zero_sub,neg_neg]; exact q.strict
  have bd : 0 < turn (Y o) j (Y d) := by
    rw [rev,eval,finish,sub_zero,reverse (Y o) (Y c),neg_neg]
    exact q.strict
  have cut : Axis Y S T {o,a} := by
    refine ⟨_,through (Y o) i,fun u h => ?_,fun u h => ?_⟩
    · obtain ⟨g,k⟩ := p.front ba bb u h
      exact ⟨g,fun e => by simp [k e]⟩
    · obtain ⟨g,k⟩ := q.front bc bd u h
      rw [rev] at g k
      exact ⟨neg_nonneg.mp g,fun e => by simp [k (neg_eq_zero.mpr e)]⟩
  exact cut.line (Compass.right_ne ba)

end VertexDecision.Slice
