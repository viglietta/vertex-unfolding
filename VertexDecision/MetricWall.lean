import VertexDecision.SlotRates
import VertexDecision.Scale

noncomputable section
namespace VertexDecision.Cap.WallLine
open Flare Plane Cell

structure Strip where
  width : ℝ
  shift : ℝ
  depth : ℝ
  pos : 0 < width
  high : 1 ≤ depth
  low : depth ≤ 2

def Strip.map (F : Strip) (x : V2) : V2 := (F.width*x.1+F.shift*x.2,F.depth*x.2)

namespace Frame
variable {C : Frame} {d ε : ℝ}

theorem distance (C : Frame) (d : ℝ) (x y : V2) :
    sq3 (C.position d x-C.position d y) =
    sq2 (flatten d C.span)*(x.1-y.1)^2 +
    2*dot2 (flatten d C.span) (flatten d C.speed)*(x.1-y.1)*(x.2-y.2) +
    (1+sq2 (flatten d C.speed))*(x.2-y.2)^2 := by
  simp only [sq3,dot3,position,Pins.realize,plan,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,sq2,dot2,flatten]
  ring

theorem no_wider (v : V2) (hd : 0 < d) (k : d ≤ 1) :
    sq2 (flatten d v) ≤ sq2 v := by
  have e := mul_le_mul_of_nonneg_right (pow_le_one₀ hd.le k (n := 2)) (sq_nonneg v.2)
  simp only [sq2,dot2,flatten]
  linarith

theorem place_in_plane (C : Frame) (hd : 0 < d) (k : d ≤ 1)
    (sep : C.span.1 ≠ 0) (small : sq2 C.speed < ε^2) (ep : 0 < ε) (el : ε ≤ 1) :
    ∃ F : Strip, |C.span.1| ≤ F.width ∧ F.width ≤ C.length ∧ |F.shift| < ε ∧
      ∃ g : V3 → V2, (∀ x, g (C.position d x) = F.map x) ∧
        ∀ x y, sq2 (F.map x-F.map y) = sq3 (C.position d x-C.position d y) := by
  let S := flatten d C.span
  let T := flatten d C.speed
  have z : C.span.1^2 ≤ sq2 S := by
    simp only [S,flatten,sq2,dot2]
    linarith [sq_nonneg (d*C.span.2)]
  have p := (sq_pos_of_ne_zero sep).trans_le z
  let l := Real.sqrt (sq2 S)
  have lp : 0 < l := Real.sqrt_pos.mpr p
  have le : l^2 = sq2 S := Real.sq_sqrt p.le
  let b := dot2 S T / l
  have be : b*l = dot2 S T := div_mul_cancel₀ _ lp.ne'
  have bl : b^2 ≤ sq2 T := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos lp)
    rw [← mul_pow,mul_comm l b,be,le]
    simp only [sq2,dot2]
    linarith [sq_nonneg (S.1*T.2-S.2*T.1)]
  have smallT : sq2 T < ε^2 := (no_wider _ hd k).trans_lt small
  have e : 1 ≤ 1+sq2 T-b^2 := by linarith
  let v := Real.sqrt (1+sq2 T-b^2)
  have vp : 0 ≤ v := Real.sqrt_nonneg _
  have ve : v^2 = 1+sq2 T-b^2 := Real.sq_sqrt (by linarith)
  let F : Strip := ⟨l,b,v,lp,by nlinarith,by nlinarith [sq_nonneg b]⟩
  refine ⟨F,?_,?_,?_,?_⟩
  · exact (sq_le_sq₀ (abs_nonneg _) lp.le).mp (by rwa [sq_abs,le])
  · exact Real.sqrt_le_sqrt (no_wider _ hd k)
  · exact (sq_lt_sq₀ (abs_nonneg _) ep.le).mp (by rw [sq_abs]; exact bl.trans_lt smallT)
  have metric (x y : V2) : sq2 (F.map x-F.map y) = sq3 (C.position d x-C.position d y) := by
    rw [distance,← le,← be]
    change (l*x.1+b*x.2-(l*y.1+b*y.2))*(l*x.1+b*x.2-(l*y.1+b*y.2)) +
      (v*x.2-v*y.2)*(v*x.2-v*y.2) = _ + (1+sq2 T)*(x.2-y.2)^2
    linear_combination (x.2-y.2)^2 * ve
  have inj : Function.Injective (C.position d) := by
    intro x y e
    have e₂ := congrArg (fun a : V3 => a.2.2) e
    change C.H-x.2 = C.H-y.2 at e₂
    have e₁ := congrArg Prod.fst e
    simp only [position,Pins.realize,plan,Prod.fst_add,Prod.smul_fst,smul_eq_mul] at e₁
    have eq := sub_right_inj.mp e₂
    rw [eq] at e₁
    exact Prod.ext (mul_right_cancel₀ sep (add_left_cancel (add_right_cancel e₁))) eq
  exact ⟨Function.extend (C.position d) F.map (fun _ => 0),fun x => inj.extend_apply _ _ x,metric⟩

end Frame
end VertexDecision.Cap.WallLine
