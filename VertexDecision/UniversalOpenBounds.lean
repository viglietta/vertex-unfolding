import VertexDecision.UniversalOpenRows

noncomputable section
namespace VertexDecision.Ten.Opening
open Flare Branches Connector Filter _root_.Topology
open Narrow (signX)

variable {r L : ℝ} {m i k : ℕ} {j : Bool} {a : ℕ → Turn} {f : ℝ → ℕ → Turn}

open Narrow (vertex model changeY)
open Shape (U V point Udata Vdata)

def alt (z : V2) := -(12/5) ≤ z.2 ∧ z.2 ≤ 12/5+3/500

theorem alt_row (pos : 0 < r) (cap : r ≤ 1/20000) (m i : ℕ) :
    ∀ x ∈ row r m i, alt x := by
  unfold row
  split_ifs <;> rintro _ ⟨x,rfl⟩ <;> fin_cases x <;>
    norm_num [alt,vertex,model,changeY,U,V,point,Udata,Vdata] <;>
      repeat' first | constructor! | linarith

theorem alt_push (r : ℝ) {x : V2} (h : alt x) (e : i+k ≤ m+1) :
    alt (push r m zero i k x) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have a : anchor r m (i+k) = (3,3/500) := by unfold anchor; split_ifs <;> first | rfl | omega
    have u := ih (by omega)
    simp [alt,push,step,forward,zero,straight,Turn.act,signX,a] at *
    constructor <;> linarith only [u.1,u.2]

theorem low_tail (pos : 0 < r) (cap : r ≤ 1/20000) :
    ∀ x ∈ tail r, x = World.stop ∨ -2 ≤ x.2 := by
  rintro _ ⟨x,rfl⟩
  fin_cases x <;> norm_num [World.stop,V,point,Vdata,Prod.ext_iff] <;> linarith

theorem band (pos : 0 < r) (cap : r ≤ 1/20000) (e : i ≤ m+2) {x : V2}
    (hx : x ∈ row r m i) :
    let y := (push r m zero i (m+3-i) x).2;
    -(5/2) ≤ y ∧ y ≤ 12/5 ∧ ((i = m+2 ∧ x = World.stop) ∨ y ≤ 599/250) := by
  have u := alt_row pos cap m i x hx
  by_cases h : i = m+2
  · subst i
    have g : x = World.stop ∨ -2 ≤ x.2 := low_tail pos cap x (by simpa [row] using hx)
    rw [show m+3-(m+2)=1 by omega]
    norm_num [push,step,zero,straight,forward,Turn.act,signX,anchor]
    refine ⟨by linarith only [pos,cap,u.2],by linarith only [pos,u.1],?_⟩
    exact g.imp_right fun w => by linarith only [w,pos]
  have v := alt_push r u (show i+(m+1-i) ≤ m+1 by omega)
  rw [show m+3-i=m+1-i+2 by omega,push_add,show i+(m+1-i)=m+1 by omega]
  norm_num [push,step,zero,straight,forward,Turn.act,signX,anchor,h]
  exact ⟨by linarith only [cap,v.1],by linarith only [pos,v.2],by linarith only [pos,v.2]⟩

theorem x_span (pos : 0 < r) (cap : r ≤ 1/20000) (e : i ≤ m+2) {x : V2}
    (hx : x ∈ row r m i) :
    let z := push r m zero i (m+3-i) x;
    -(3*m+11:ℝ) < z.1 ∧ z.1 < 3 := by
  have lo (n : ℕ) : x.1-3*(n:ℝ) ≤ (push r m zero i n x).1 := by
    induction n with
    | zero => simp [push]
    | succ n ih =>
      have b := (anchor_base pos cap m (i+n)).2.1
      simp only [push,Function.comp_apply,step,forward,zero,straight,Turn.act,signX,
        Bool.false_eq_true,ite_false,Nat.cast_succ]
      linarith only [ih,b]
  obtain ⟨h,b⟩ := (row_bounds pos cap m i).span x hx
  have v : ((m+3-i:ℕ):ℝ) ≤ (m:ℝ)+3 := by exact_mod_cast (by omega : m+3-i ≤ m+3)
  have w : (1:ℝ) ≤ ((m+3-i:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ m+3-i)
  constructor
  · linarith only [h,v,lo (m+3-i)]
  linarith only [b,w,push_far pos cap m i (m+3-i) x]

end VertexDecision.Ten.Opening
