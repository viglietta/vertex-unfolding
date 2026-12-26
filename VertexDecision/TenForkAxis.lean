import VertexDecision.TenForkSpan

noncomputable section
namespace VertexDecision.Ten.Fork
open Flare

def order : Fin 10 → Fin 10
  | 0 => 2
  | 1 => 1
  | 2 => 3
  | 3 => 0
  | 4 => 4
  | 5 => 9
  | 6 => 5
  | 7 => 8
  | 8 => 6
  | 9 => 7

set_option maxHeartbeats 1800000 in
theorem slope_bounds {d u v z k : ℝ} (h : Corners d u v z)
    (lo : -(d/10000) ≤ k) (hi : k < 0) :
    StrictMono (fun i => Shape.proj k (vertex d u v z (order i))) ∧
    ∀ i, |Shape.proj k (vertex d u v z i)-Shape.proj k (vertex d u v z (i+1))| < limit i := by
  have bounds (x : ℝ) (a : 0 ≤ x) (b : x ≤ 1) : k ≤ k*x ∧ k*x ≤ 0 :=
    ⟨by linarith only [mul_le_mul_of_nonpos_left b hi.le],mul_nonpos_of_nonpos_of_nonneg hi.le a⟩
  obtain ⟨dx,dy⟩ := bounds d h.pos.le (by linarith only [h.hi])
  obtain ⟨ux,uy⟩ := bounds u (by linarith only [h.ul,h.pos]) (by linarith only [h.uh,h.hi])
  obtain ⟨vx,vy⟩ := bounds v (by linarith only [h.vl,h.pos]) (by linarith only [h.vh,h.hi])
  constructor
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;>
      norm_num [Shape.proj,vertex,order,Fin.reduceFinMk] <;>
      linarith only [lo,hi,dx,dy,ux,uy,vx,vy,h.pos,h.hi,h.ul,h.uh,h.zl,h.zh]
  intro i
  rw [abs_lt]
  fin_cases i <;>
    norm_num [Shape.proj,vertex,limit,Fin.reduceAdd,Fin.reduceFinMk] <;>
    constructor <;> linarith only [lo,hi,dx,dy,ux,uy,vx,vy,h.pos,h.hi,h.ul,h.uh,h.zl,h.zh]

def axis (d : ℝ) : V2 := -Narrow.axis (-(d/25000))

theorem axis_ok {L : ℝ} (big : 10000 ≤ L) :
    sq2 (axis (1/L)) = 1 ∧ Function.Injective (fun i => dot2 (axis (1/L)) (tile L i)) ∧
    ∀ i, (i ≠ 2 → dot2 (axis (1/L)) (tile L 2) < dot2 (axis (1/L)) (tile L i)) ∧
      |dot2 (axis (1/L)) (tile L i) - dot2 (axis (1/L)) (tile L (i+1))| < limit i := by
  let d := 1/L
  have h := scaled big
  have lo : 0 < d := h.pos
  have hi : d ≤ 1/10000 := h.hi
  let t := -(d/25000)
  let k := 8*t/(16-t^2)
  have den : 15 ≤ 16-t^2 := by unfold t; nlinarith only [lo,hi]
  have dp : 0 < 16-t^2 := by linarith only [den]
  have l : -(d/10000) ≤ k := by
    unfold k
    rw [le_div_iff₀ dp]
    have b := mul_le_mul_of_nonneg_left den lo.le
    unfold t at b ⊢
    linarith only [lo,b]
  have u : k < 0 := div_neg_of_neg_of_pos (by unfold t; linarith only [lo]) dp
  obtain ⟨sorted,short⟩ := slope_bounds h l u
  let c := (16-t^2)/(16+t^2)
  have cp : 0 < c := by unfold c; positivity
  have cl : c ≤ 1 := by unfold c; rw [div_le_one (by positivity)]; nlinarith
  have factor (i : Fin 10) : dot2 (axis (1/L)) (tile L i) = c*Shape.proj k (tile L i) := by
    change dot2 (-Narrow.axis t) _ = _
    simp only [dot2,Narrow.axis,Prod.fst_neg,Prod.snd_neg,c,k,Shape.proj]
    field_simp
    ring
  have onto : Function.Surjective order := by unfold Function.Surjective; decide
  refine ⟨?_,?_,fun i => ⟨?_,?_⟩⟩
  · simpa only [axis,sq2,dot2,Prod.fst_neg,Prod.snd_neg,neg_mul_neg] using Narrow.axis_length t
  · intro i j eq
    obtain ⟨a,rfl⟩ := onto i
    obtain ⟨b,rfl⟩ := onto j
    change dot2 _ _ = dot2 _ _ at eq
    rw [factor,factor] at eq
    exact congrArg order (sorted.injective (mul_left_cancel₀ cp.ne' eq))
  · intro ne
    obtain ⟨j,rfl⟩ := onto i
    have pos : 0 < j := lt_of_le_of_ne (Fin.zero_le j)
      (fun e => ne (by rw [← e]; rfl))
    rw [factor,factor]
    exact mul_lt_mul_of_pos_left (sorted pos) cp
  rw [factor,factor,← mul_sub,abs_mul,abs_of_pos cp]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) cl) (short i)

end VertexDecision.Ten.Fork
