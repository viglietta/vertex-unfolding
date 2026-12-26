import VertexDecision.TenShapeWidth

noncomputable section
namespace VertexDecision.Ten.Shape
open Flare

def AxisOK {n : ℕ} [NeZero n] (f : Fin n → V2) (e : Fin n) (a : V2) : Prop :=
  sq2 a = 1 ∧ Function.Injective (fun i => dot2 a (f i)) ∧
  ∀ i, (i ≠ e → dot2 a (f e) < dot2 a (f i)) ∧
    |dot2 a (f i) - dot2 a (f (i+1))| < 237/100

def proj (k : ℝ) (p : V2) := p.2+k*p.1

private theorem via_order {n : ℕ} {f : Fin (n+1) → V2} {e : Fin (n+1)} {t : ℝ}
    {ord : Fin (n+1) → Fin (n+1)}
    (den : 0 < 16-t^2) (last : ord (Fin.last n) = e)
    (sorted : StrictMono (fun i => proj (8*t/(16-t^2)) (f (ord i))))
    (short : ∀ i, |proj (8*t/(16-t^2)) (f i)-proj (8*t/(16-t^2)) (f (i+1))| < 237/100) :
    AxisOK f e (Narrow.axis t) := by
  let k := 8*t/(16-t^2)
  let c := (16-t^2)/(16+t^2)
  have cp : 0 < c := by unfold c; positivity
  have cl : c ≤ 1 := by
    unfold c
    rw [div_le_one (by positivity)]
    nlinarith
  have factor (j : Fin (n+1)) : dot2 (Narrow.axis t) (f j) = -(c*proj k (f j)) := by
    simp only [dot2,Narrow.axis,c,k,proj]
    field_simp
    ring
  have inj : Function.Injective ord := by
    intro i j eq
    apply sorted.injective
    exact congrArg (fun l => proj k (f l)) eq
  have onto := Finite.surjective_of_injective inj
  refine ⟨Narrow.axis_length t,?_,fun i => ⟨?_,?_⟩⟩
  · intro i j eq
    obtain ⟨u,rfl⟩ := onto i
    obtain ⟨v,rfl⟩ := onto j
    change dot2 _ _ = dot2 _ _ at eq
    rw [factor,factor] at eq
    exact congrArg ord (sorted.injective (mul_left_cancel₀ cp.ne' (neg_injective eq)))
  · intro ne
    obtain ⟨u,rfl⟩ := onto i
    have lt : u < Fin.last n := Fin.lt_last_iff_ne_last.mpr
      (fun eq => ne ((congrArg ord eq).trans last))
    rw [factor,factor,← last]
    exact neg_lt_neg (mul_lt_mul_of_pos_left (sorted lt) cp)
  rw [factor,factor,neg_sub_neg,← mul_sub,abs_mul,abs_of_pos cp,abs_sub_comm]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) cl) (short i)

def Uorder : Fin 9 → Fin 9
  | 0 => 7
  | 1 => 8
  | 2 => 6
  | 3 => 0
  | 4 => 1
  | 5 => 2
  | 6 => 5
  | 7 => 4
  | 8 => 3

def Vorder : Fin 8 → Fin 8
  | 0 => 6
  | 1 => 7
  | 2 => 5
  | 3 => 0
  | 4 => 1
  | 5 => 2
  | 6 => 4
  | 7 => 3

set_option maxHeartbeats 1500000 in
theorem U_projection {r : ℝ} (pos : 0 < r) (hi : r ≤ 1/20000) :
    AxisOK (U r) 3 (Narrow.axis (-(7/5000))) := by
  let t : ℝ := -(7/5000)
  let k := 8*t/(16-t^2)
  have den : 0 < 16-t^2 := by norm_num [t]
  have l : -(71/100000) ≤ k := by norm_num [k,t]
  have h : k ≤ -(69/100000) := by norm_num [k,t]
  apply via_order (ord:=Uorder) den (by decide)
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    change proj k (U r (Uorder i.castSucc)) < proj k (U r (Uorder i.succ))
    fin_cases i <;> norm_num [Uorder,proj,U,point,Udata,Fin.reduceFinMk] <;>
      linarith only [l,h,pos,hi]
  intro i
  change |proj k (U r i)-proj k (U r (i+1))| < 237/100
  rw [abs_lt]
  fin_cases i <;> norm_num [proj,U,point,Udata,Fin.reduceFinMk,Fin.reduceAdd] <;>
    constructor <;> linarith only [l,h,pos,hi]

set_option maxHeartbeats 1500000 in
theorem V_projection {r : ℝ} (pos : 0 < r) (hi : r ≤ 1/20000) :
    AxisOK (V r) 3 (Narrow.axis (8/5*r)) := by
  let t := 8/5*r
  let k := 8*t/(16-t^2)
  have den : 0 < 16-t^2 := by unfold t; nlinarith only [pos,hi]
  have l : 8/10*r ≤ k := by
    unfold k
    rw [le_div_iff₀ den]
    have w := mul_nonneg pos.le (sq_nonneg t)
    unfold t at w ⊢
    linarith only [w]
  have h : k ≤ 81/100*r := by
    unfold k
    rw [div_le_iff₀ den]
    have u : 159/10 ≤ 16-t^2 := by unfold t; nlinarith only [pos,hi]
    have w := mul_le_mul_of_nonneg_left u pos.le
    unfold t at w ⊢
    linarith only [w,pos]
  apply via_order (ord:=Vorder) den (by decide)
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    change proj k (V r (Vorder i.castSucc)) < proj k (V r (Vorder i.succ))
    fin_cases i <;> norm_num [Vorder,proj,V,point,Vdata,Fin.reduceFinMk] <;>
      linarith only [l,h,pos,hi]
  intro i
  change |proj k (V r i)-proj k (V r (i+1))| < 237/100
  rw [abs_lt]
  fin_cases i <;> norm_num [proj,V,point,Vdata,Fin.reduceFinMk,Fin.reduceAdd] <;>
    constructor <;> linarith only [l,h,pos,hi]

end VertexDecision.Ten.Shape
