import VertexDecision.UniversalTimeDarts
import VertexMachine.Parameters
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR Flare Flare.Sections Relation

namespace VertexMachine.Check
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

def Between (s : Prop) (x y : ℝ) := x ≤ y ∧ (s → x < y)

theorem interval {I : Type} [Fintype I] (a b : I → Prop) (u : I → ℝ) (s : I → Prop)
    (h : ∀ i j, a i → b j → Between (s i ∨ s j) (u i) (u j)) :
    ∃ z, (∀ i, a i → Between (s i) (u i) z) ∧ ∀ j, b j → Between (s j) z (u j) := by
  let l := Finset.univ.filter a
  let r := Finset.univ.filter b
  have ha (i) : i ∈ l ↔ a i := by simp [l]
  have hb (i) : i ∈ r ↔ b i := by simp [r]
  by_cases ll : l.Nonempty
  · obtain ⟨i,hi,il⟩ := Finset.exists_max_image l u ll
    by_cases rr : r.Nonempty
    · obtain ⟨j,hj,jr⟩ := Finset.exists_min_image r u rr
      have e := (h i j ((ha i).mp hi) ((hb j).mp hj)).1
      rcases e.eq_or_lt with e | e
      · refine ⟨u j,fun k hk => ?_,fun k hk => ?_⟩
        · have q := h k j hk ((hb j).mp hj)
          exact ⟨q.1,fun t => q.2 (.inl t)⟩
        · rw [← e]
          have q := h i k ((ha i).mp hi) hk
          exact ⟨q.1,fun t => q.2 (.inr t)⟩
      obtain ⟨z,q,t⟩ := exists_between e
      exact ⟨z,fun k hk => ⟨(il k ((ha k).mpr hk)).trans q.le, fun _ =>
        lt_of_le_of_lt (il k ((ha k).mpr hk)) q⟩,
        fun k hk => ⟨t.le.trans (jr k ((hb k).mpr hk)),fun _ =>
          lt_of_lt_of_le t (jr k ((hb k).mpr hk))⟩⟩
    refine ⟨u i + 1,fun k hk => ?_,fun k hk => (rr ⟨k,(hb k).mpr hk⟩).elim⟩
    have t := il k ((ha k).mpr hk)
    exact ⟨by linarith,fun _ => by linarith⟩
  by_cases rr : r.Nonempty
  · obtain ⟨j,hj,jr⟩ := Finset.exists_min_image r u rr
    refine ⟨u j - 1,fun k hk => (ll ⟨k,(ha k).mpr hk⟩).elim,fun k hk => ?_⟩
    have t := jr k ((hb k).mpr hk)
    exact ⟨by linarith,fun _ => by linarith⟩
  exact ⟨0, fun k hk => (ll ⟨k,(ha k).mpr hk⟩).elim,fun k hk => (rr ⟨k,(hb k).mpr hk⟩).elim⟩

theorem project {I : Type} [Fintype I] (a b : I → ℝ) (s : I → Prop) :
    (∃ z : ℝ, ∀ i, Between (s i) 0 (a i * z + b i)) ↔
    (∀ i, a i = 0 → Between (s i) 0 (b i)) ∧
    (∀ i j, 0 < a i → a j < 0 → Between (s i ∨ s j) 0 (a i * b j - a j * b i)) := by
  constructor
  · rintro ⟨z,q⟩
    refine ⟨fun i hi => by simpa [hi] using q i,fun i j hi hj => ?_⟩
    have m := mul_nonneg hi.le (q j).1
    have n := mul_nonpos_of_nonpos_of_nonneg hj.le (q i).1
    refine ⟨by linarith, ?_⟩
    rintro (p | p)
    · linarith [mul_neg_of_neg_of_pos hj ((q i).2 p)]
    linarith [mul_pos hi ((q j).2 p)]
  rintro ⟨m,n⟩
  obtain ⟨z,l,r⟩ := interval (fun i => 0 < a i) (fun i => a i < 0)
    (fun i => -b i / a i) s (by
      intro i j hi hj
      obtain ⟨u,t⟩ := n i j hi hj
      constructor
      · rw [div_le_iff₀ hi, div_mul_eq_mul_div, le_div_iff_of_neg hj]
        linarith
      intro e
      rw [div_lt_iff₀ hi, div_mul_eq_mul_div, lt_div_iff_of_neg hj]
      linarith [t e])
  refine ⟨z,fun i => ?_⟩
  rcases lt_trichotomy (a i) 0 with e | e | e
  · have p := r i e
    exact ⟨by linarith [(le_div_iff_of_neg e).mp p.1],
      fun h => by linarith [(lt_div_iff_of_neg e).mp (p.2 h)]⟩
  · simpa [e] using m i e
  have p := l i e
  exact ⟨by linarith [(div_le_iff₀ e).mp p.1],
    fun h => by linarith [(div_lt_iff₀ e).mp (p.2 h)]⟩


structure Rule (n : ℕ) where
  coeff : Fin n → ℚ
  strict : Prop

namespace Rule
variable {n : ℕ} {I : Type}

def eval (r : Rule n) (y : Fin n → ℝ) := ∑ k, (r.coeff k : ℝ) * y k

def possible (l : I → Rule n) := ∃ y, ∀ i, Between (l i).strict 0 ((l i).eval y)

def rest (r : Rule (n+1)) : Rule n := ⟨fun i => r.coeff i.succ, r.strict⟩

def combine (r t : Rule (n+1)) : Rule n :=
  if r.coeff 0 = 0 then r.rest
  else if 0 < r.coeff 0 ∧ t.coeff 0 < 0 then
    ⟨fun k => r.coeff 0 * t.coeff k.succ - t.coeff 0 * r.coeff k.succ,r.strict ∨ t.strict⟩
  else ⟨fun _ => 0,False⟩

theorem unpack (r : Rule (n+1)) (y : Fin (n+1) → ℝ) :
    r.eval y = r.coeff 0 * y 0 + r.rest.eval (fun i => y i.succ) := by
  rw [eval,Fin.sum_univ_succ]
  rfl

theorem projection [Fintype I] (l : I → Rule (n+1)) :
    possible l ↔ possible (fun i : I × I => (l i.1).combine (l i.2)) := by
  let a (i : I) := ((l i).coeff 0 : ℝ)
  let b (y : Fin n → ℝ) (i : I) := (l i).rest.eval y
  let s (i : I) := (l i).strict
  have p : possible l ↔ ∃ y, ∃ z : ℝ, ∀ i, Between (s i) 0 (a i * z + b y i) := by
    constructor
    · rintro ⟨v,t⟩
      exact ⟨fun k => v k.succ,v 0,fun i => by simpa only [unpack] using t i⟩
    rintro ⟨y,z,h⟩
    refine ⟨Fin.cons z y,fun i => ?_⟩
    rw [unpack]
    simpa only [Fin.cons_zero,Fin.cons_succ] using h i
  rw [p,possible]
  apply exists_congr
  intro y
  rw [project]
  have zero (i) : a i = 0 ↔ (l i).coeff 0 = 0 := by simp [a]
  have pos (i) : 0 < a i ↔ 0 < (l i).coeff 0 := by simp [a]
  have neg (i) : a i < 0 ↔ (l i).coeff 0 < 0 := by simp [a]
  have calcEq (i j : I) :
      eval (n:=n) ⟨fun k => (l i).coeff 0 * (l j).coeff k.succ -
        (l j).coeff 0 * (l i).coeff k.succ,s i ∨ s j⟩ y =
      a i * b y j - a j * b y i := by
    simp only [a,b,rest,eval,Rat.cast_sub,Rat.cast_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  constructor
  · rintro ⟨h,t⟩ ⟨i,j⟩
    dsimp only
    rw [combine]
    split
    · rename_i e
      exact h i ((zero i).mpr e)
    split
    · rename_i e
      rw [calcEq]
      exact t i j ((pos i).mpr e.1) ((neg j).mpr e.2)
    simp [Between,eval]
  intro h
  constructor
  · intro i e
    have v := h (i,i)
    simp only [combine,ite_eq_left ((zero i).mp e)] at v
    exact v
  intro i j u v
  have e := (pos i).mp u
  have t := h (i,j)
  simp only [combine,ite_eq_right e.ne',ite_eq_left (And.intro e ((neg j).mp v))] at t
  rw [← calcEq]
  exact t

end Rule

end
end VertexMachine.Check
