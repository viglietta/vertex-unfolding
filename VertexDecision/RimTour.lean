import VertexDecision.Topology

noncomputable section
namespace VertexDecision.Rim
open Flare Relation VertexDecision.Topology
open scoped Classical

variable {X : Type} {R : X → X → Prop}

structure Regular (R : X → X → Prop) : Prop where
  simple : ∀ x, ¬ R x x
  both : ∀ x y, R x y → R y x
  degree : ∀ x y, R x y → ExactlyTwo (R x)

structure Chain (R : X → X → Prop) (m : ℕ) (f : ℕ → X) : Prop where
  unique : ∀ {i j}, i ≤ m → j ≤ m → f i = f j → i = j
  step : ∀ i, i < m → R (f i) (f (i+1))

structure Tour (R : X → X → Prop) where
  m : ℕ
  f : ℕ → X
  long : 2 ≤ m
  path : Chain R m f
  close : R (f m) (f 0)
  regular : Regular R

namespace Chain

variable {m : ℕ} {f : ℕ → X}

theorem middle (h : Chain R m f) (r : Regular R)
    {i : ℕ} (lo : 0 < i) (hi : i < m) {z : X} (e : R (f i) z) :
    z = f (i-1) ∨ z = f (i+1) := by
  have left := r.both _ _ (h.step (i-1) (by omega))
  rw [Nat.sub_add_cancel lo] at left
  exact two_exhaust (r.degree _ _ e) left (h.step i hi)
    (fun eq => by have := h.unique (by omega) (by omega) eq; omega) e

theorem extend (h : Chain R m f) {z : X} (e : R (f m) z)
    (fresh : ∀ i, i ≤ m → f i ≠ z) :
    ∃ g, Chain R (m+1) g ∧ ∀ i, i ≤ m → g i = f i := by
  let g := fun i => if i ≤ m then f i else z
  have old (i) (hi : i ≤ m) : g i = f i := by simp [g,hi]
  have last : g (m+1) = z := by simp [g]
  refine ⟨g,⟨?_,?_⟩,old⟩
  · intro i j hi hj eq
    rcases Nat.eq_or_lt_of_le hi with rfl|a <;> rcases Nat.eq_or_lt_of_le hj with rfl|b
    · rfl
    · rw [last,old _ (by omega)] at eq
      exact (fresh j (by omega) eq.symm).elim
    · rw [last,old _ (by omega)] at eq
      exact (fresh i (by omega) eq).elim
    · rw [old i (by omega),old j (by omega)] at eq
      exact h.unique (by omega) (by omega) eq
  · intro i hi
    by_cases e' : i = m
    · subst i
      rw [old _ le_rfl,last]
      exact e
    rw [old i (by omega),old (i+1) (by omega)]
    exact h.step i (by omega)

theorem next (h : Chain R m f) (r : Regular R) (long : 2 ≤ m) :
    R (f m) (f 0) ∨ ∃ g, Chain R (m+1) g ∧ ∀ i, i ≤ m → g i = f i := by
  have prev := r.both _ _ (h.step (m-1) (by omega))
  rw [Nat.sub_add_cancel (by omega)] at prev
  have other : ∃ z, R (f m) z ∧ z ≠ f (m-1) := by
    obtain ⟨x,y,n,t⟩ := r.degree _ _ prev
    rcases (t _).mp prev with a|a
    · exact ⟨y,(t _).mpr (.inr rfl),by rw [a]; exact n.symm⟩
    exact ⟨x,(t _).mpr (.inl rfl),by rw [a]; exact n⟩
  obtain ⟨z,e,ne⟩ := other
  by_cases back : f 0 = z
  · exact .inl (back.symm ▸ e)
  right
  apply h.extend e
  intro i le eq
  by_cases zero : i = 0
  · exact back (zero ▸ eq)
  by_cases last : i = m
  · subst i
    exact r.simple _ (by rwa [← eq] at e)
  have zx := r.both _ _ e
  rw [← eq] at zx
  rcases h.middle r (by omega) (by omega) zx with a|a
  · have : m = i-1 := h.unique le_rfl (by omega) a
    omega
  have : m = i+1 := h.unique le_rfl (by omega) a
  exact ne (eq.symm.trans (congrArg f (by omega)))

theorem bound [Fintype X] (h : Chain R m f) : m < Fintype.card X := by
  let a : Fin (m+1) → X := fun i => f i.val
  have inj : Function.Injective a := by
    intro i j e
    exact Fin.ext (h.unique (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) e)
  simpa using Fintype.card_le_of_injective a inj

theorem complete [Fintype X] (h : Chain R m f) (r : Regular R) (long : 2 ≤ m) :
    ∃ t : Tour R, m ≤ t.m ∧ ∀ i, i ≤ m → t.f i = f i := by
  let choices := (Finset.range (Fintype.card X)).filter (fun j => m ≤ j ∧
    ∃ g, Chain R j g ∧ ∀ i, i ≤ m → g i = f i)
  have has : m ∈ choices := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr h.bound,le_rfl,f,h,fun _ _ => rfl⟩
  obtain ⟨j,hj,max⟩ := Finset.exists_max_image choices id ⟨m,has⟩
  obtain ⟨_,mj,g,p,old⟩ := Finset.mem_filter.mp hj
  rcases p.next r (long.trans mj) with e|⟨q,qchain,o⟩
  · exact ⟨⟨j,g,long.trans mj,p,e,r⟩,mj,old⟩
  have hit : j+1 ∈ choices := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr qchain.bound,by omega,q,qchain,
      fun i hi => (o _ (hi.trans mj)).trans (old _ hi)⟩
  exact (Nat.not_succ_le_self j (max _ hit)).elim

end Chain

namespace Tour
variable (t : Tour R)

theorem neighbor {i : ℕ} (hi : i ≤ t.m) {z : X} (e : R (t.f i) z) :
    ∃ j, j ≤ t.m ∧ t.f j = z := by
  have m := t.long
  have use {a b i : ℕ} (ha : a ≤ t.m) (hb : b ≤ t.m) (ne : a ≠ b)
      (ea : R (t.f i) (t.f a)) (eb : R (t.f i) (t.f b)) (hit : R (t.f i) z) :
      ∃ j, j ≤ t.m ∧ t.f j = z := by
    rcases two_exhaust (t.regular.degree _ _ hit) ea eb
      (fun eq => ne (t.path.unique ha hb eq)) hit with h|h
    · exact ⟨_,ha,h.symm⟩
    exact ⟨_,hb,h.symm⟩
  by_cases f : i = 0
  · subst i
    exact use (a := 1) (b := t.m) (by omega) le_rfl (by omega) (t.path.step 0 (by omega))
      (t.regular.both _ _ t.close) e
  by_cases l : i = t.m
  · subst i
    have left := t.regular.both _ _ (t.path.step (t.m-1) (by omega))
    rw [Nat.sub_add_cancel (by omega)] at left
    exact use (a := t.m-1) (b := 0) (by omega) (by omega) (by omega) left t.close e
  rcases t.path.middle t.regular (by omega) (by omega) e with h|h
  · exact ⟨i-1,by omega,h.symm⟩
  exact ⟨i+1,by omega,h.symm⟩

theorem covers {z : X} (walk : ReflTransGen R (t.f 0) z) :
    ∃ i, i ≤ t.m ∧ t.f i = z := by
  induction walk with
  | refl => exact ⟨0,Nat.zero_le _,rfl⟩
  | tail _ e ih =>
    obtain ⟨i,hi,rfl⟩ := ih
    exact t.neighbor hi e

def rank (x : X) :=
  if h : ∃ i, i ≤ t.m ∧ t.f i = x then Nat.find h else t.m + 1

theorem at_rank {i : ℕ} (hi : i ≤ t.m) : t.rank (t.f i) = i := by
  have hit : ∃ j, j ≤ t.m ∧ t.f j = t.f i := ⟨i,hi,rfl⟩
  unfold rank
  rw [dite_eq_left hit]
  exact t.path.unique (Nat.find_spec hit).1 hi (Nat.find_spec hit).2

theorem reaches {z : X} (walk : ReflTransGen R (t.f 0) z) :
    t.rank z ≤ t.m ∧ t.f (t.rank z) = z := by
  obtain ⟨i,h,rfl⟩ := t.covers walk
  rw [t.at_rank h]
  exact ⟨h,rfl⟩

end Tour
end VertexDecision.Rim
