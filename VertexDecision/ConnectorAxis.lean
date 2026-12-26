import VertexDecision.ConnectorWidth

noncomputable section
namespace VertexDecision.Ten.Connector
open Flare
variable {L r q : ℝ}

def order : Fin 10 → Fin 10
  | 0 => 7
  | 1 => 8
  | 2 => 9
  | 3 => 6
  | 4 => 5
  | 5 => 4
  | 6 => 3
  | 7 => 0
  | 8 => 1
  | _ => 2

theorem distinct_depths (big : 40000 ≤ L) :
    2*L*long L < 6/5 ∧ 9/5 < L*short L := by
  have p : 0 < L := by linarith
  constructor
  · rw [long,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    have e : 0 < 17/10/L := by positivity
    linarith only [big,mul_pos p e]
  rw [short,← mul_div_assoc,lt_div_iff₀ (by positivity)]
  have e : 11/10/L ≤ 1/100 := by rw [div_le_iff₀ p]; linarith
  linarith only [big,mul_le_mul_of_nonneg_left e p.le]

set_option maxHeartbeats 1400000 in
theorem ordered (big : 40000 ≤ L) :
    StrictMono (fun i => (plate L (long L) (short L) (order i)).2) := by
  have h := (design big).1
  obtain ⟨a,b⟩ := distinct_depths big
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> norm_num [plate,order,Fin.reduceFinMk] <;>
    linarith only [a,b,h.p,h.u,h.p',h.u',big,h.lo,h.hi']

def limit (L : ℝ) (i : Fin 10) : ℝ :=
  if i = 4 ∨ i = 9 then 5/2*L-1 else 2

set_option maxHeartbeats 1200000 in
theorem Fit.spans (h : Fit L r q) (i : Fin 10) :
    |(plate L r q i).2-(plate L r q (i+1)).2| < limit L i := by
  rw [abs_lt]
  fin_cases i <;> norm_num [limit,plate,Fin.reduceFinMk,Fin.reduceAdd] <;>
    constructor <;> linarith only [h.big,h.lo,h.hi,h.lo',h.hi',h.p,h.u,h.p',h.u']

theorem vertical (big : 40000 ≤ L) :
    let f := plate L (long L) (short L)
    Function.Injective (fun i => (f i).2) ∧
    (∀ i, i ≠ 7 → (f 7).2 < (f i).2) ∧
    (∀ i, i ≠ 2 → (f i).2 < (f 2).2) := by
  intro f
  have sorted := ordered big
  have onto : Function.Surjective order := by
    intro j
    have all : ∀ v, ∃ k, order k = v := by decide
    exact all j
  refine ⟨?_,?_,?_⟩
  · intro i j e
    obtain ⟨u,rfl⟩ := onto i
    obtain ⟨v,rfl⟩ := onto j
    exact congrArg order (sorted.injective e)
  · intro i ne
    obtain ⟨u,rfl⟩ := onto i
    exact sorted (show (0 : Fin 10) < u from Fin.pos_iff_ne_zero.mpr
      (fun eq => ne (congrArg order eq)))
  intro i ne
  obtain ⟨u,rfl⟩ := onto i
  exact sorted (Fin.lt_last_iff_ne_last.mpr (fun eq => ne (congrArg order eq)))

end VertexDecision.Ten.Connector
