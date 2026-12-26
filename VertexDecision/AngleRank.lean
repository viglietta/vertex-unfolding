import VertexDecision.AngleEvents
import VertexDecision.RankCost

namespace VertexDecision.DiskSection.Angle
open Flare DiskArms Tilt

variable {D : Type} [Fintype D]

def below (u : D → Fin 3 → P3) (k : ℚ) (i : D) :=
  Finset.univ.filter fun j => atAngle (u j 0) 0 k < atAngle (u i 0) 0 k

def score (u : D → Fin 3 → P3) (k : ℚ) (i : D) := ((below u k i).card:ℚ)+1

def test (m : ℚ) (u : D → Fin 3 → P3) (k : ℚ) :=
  120*m*count D*|k| ≤ 1 ∧
  (∀ i j, i ≠ j → score u k i+1 ≤ score u k j ∨ score u k j+1 ≤ score u k i) ∧
  ∀ i j, score u k i+1 ≤ score u k j → ∀ a b,
    atAngle (u i a) (split (count D) (score u k i)) k <
      atAngle (u j b) (split (count D) (score u k i)) k

instance [DecidableEq D] (m : ℚ) (u : D → Fin 3 → P3) (k : ℚ) : Decidable (test m u k) := by
  unfold test
  infer_instance

def feasible [DecidableEq D] (m : ℚ) (u : D → Fin 3 → P3) :=
  (samples (events m u)).filter (test m u)

def selected [DecidableEq D] (m : ℚ) (u : D → Fin 3 → P3) :=
  if h : (feasible m u).Nonempty then (feasible m u).min' h else 0

def assign [DecidableEq D] (m : ℚ) (u : D → Fin 3 → P3) (i : D) := score u (selected m u) i

variable {m : ℚ} {u : D → Fin 3 → P3} {r : D → ℝ} {v : D → Fin 3 → V3} {a : ℝ} {b : ℚ}

theorem score_eq (p : SortedBy m v r)
    (cmp : ∀ i j, r i+1 ≤ r j → atAngle (u i 0) 0 b < atAngle (u j 0) 0 b) (i : D) :
    (score u b i:ℝ) = r i := by
  have h : below u b i = underRank r i := by
    ext j
    rw [below,underRank,Finset.mem_filter,Finset.mem_filter]
    refine and_congr_right fun _ => ⟨fun y => ?_,cmp _ _⟩
    have ne : j ≠ i := by rintro rfl;exact lt_irrefl _ y
    exact (p.unique _ _ ne).resolve_right (fun e => (cmp i j e).not_ge y.le)
  rw [score,h,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]
  exact (p.index i).symm

theorem feasible_ok [DecidableEq D] (mp : 0 < (m:ℝ))
    (p : SortedBy m v r) (eq : ∀ d i, real3 (u d i) = v d i) :
    (feasible m u).Nonempty := by
  obtain ⟨a,h,t⟩ := p.view
  have qp : 0 < slots D := zero_lt_one.trans_le (slots_one D)
  have h' : |a| ≤ (limit D m:ℝ) := by
    simp only [limit,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,count_cast]
    exact (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  obtain ⟨b,w,q,k⟩ := choose (s:=events m u) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    (Finset.mem_insert_self _ _) h'
  have c (i j) (l : r i+1 ≤ r j) : atAngle (u i 0) 0 b < atAngle (u j 0) 0 b := by
    apply keeps_lt k (start_mem m u i j)
    rw [eq,eq,Rat.cast_zero]
    exact (t _ _ l).1
  have g := score_eq p c
  have y (i j) : score u b i + 1 ≤ score u b j ↔ r i+1 ≤ r j := by
    rw [← g i,← g j]
    exact_mod_cast Iff.rfl
  refine ⟨b,Finset.mem_filter.mpr ⟨w,?_,fun i j ne => ?_,fun i j e l z => ?_⟩⟩
  · simp only [limit,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,count_cast] at q
    have t := (le_div_iff₀ (by positivity : 0 < 120 * (m:ℝ) * slots D)).mp q
    rw [mul_comm,← count_cast] at t
    exact_mod_cast t
  · rw [y,y]
    exact p.unique i j ne
  · apply keeps_lt k (split_mem m u i j l z (Finset.card_le_univ (below u b i)))
    rw [split_cast,count_cast,eq,eq]
    change (divider a (barrier (slots D) (score u b i))).atPt (v i l) <
      (divider a (barrier (slots D) (score u b i))).atPt (v j z)
    rw [g]
    exact (t i j ((y _ _).mp e)).2 l z

end VertexDecision.DiskSection.Angle
