import VertexDecision.SlotBatch

noncomputable section
namespace VertexDecision.Cap.WallLine
open Flare Plane Cell

variable {a b : V2} {α h r x y z : ℝ}

def Foot (α : ℝ) (a : V2) := 0 < a.2 ∧ (Inside a α ∨ 2*|1-a.1| < α*a.2)
def Cut (α h x : ℝ) := α*h ≤ x ∧ x ≤ 1-α*h

theorem Cut.range (s : Small α h r) (k : Cut α h x) : 0 < x ∧ x < 1 := by
  have p := mul_pos s.rate s.rise
  exact ⟨p.trans_le k.1,k.2.trans_lt (sub_lt_self _ p)⟩

theorem pulse (s : Small α h r) (f : 0 < z) (k : 2*|y| < α*z)
    (m : Cut α h x) {t u : ℝ} (g : α*h ≤ t) (a : y ≤ u) :
    0 < t*z+h*bulge r x*u := by
  obtain ⟨p,q⟩ := m.range s
  have B := bulge_size s.weak s.mild p q
  have a' := mul_le_mul_of_nonneg_left ((neg_le_abs y).trans' (by linarith : -u ≤ -y))
    (mul_nonneg s.rise.le (by linarith only [B.1] : 0 ≤ bulge r x))
  have b := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left B.2 s.rise.le) (abs_nonneg y)
  linarith only [a',b,mul_le_mul_of_nonneg_right g f.le,mul_lt_mul_of_pos_left k s.rise]

theorem Foot.edges (g : Foot α a) (s : Small α h r) (k : Cut α h x) :
    0 < Cell.turn (0,0) (bend h r x) a ∧ 0 < Cell.turn (bend h r x) (1,0) a := by
  have t : Cell.turn (0,0) (bend h r x) a = x*a.2+h*bulge r x*a.1 := by
    simp [Cell.turn,det,bend]
  have u : Cell.turn (bend h r x) (1,0) a =
      (1-x)*a.2+h*bulge r x*(1-a.1) := by simp [Cell.turn,det,bend]; ring
  rw [t,u]
  have f : α*h ≤ 1-x := by linarith only [k.2]
  rcases g.2 with l|l
  · unfold Inside at l
    have m : 2*|-a.1| < α*a.2 := by rwa [abs_neg]
    exact ⟨pulse s g.1 l k k.1 le_rfl,pulse s g.1 m k f (by linarith)⟩
  · have m : 2*|-(1-a.1)| < α*a.2 := by rwa [abs_neg]
    exact ⟨pulse s g.1 m k k.1 (by linarith),pulse s g.1 l k f le_rfl⟩

theorem amplitude (s : Small α h r) (f : 0 < z) (k : 2*|x| < α*z) {m n : ℝ}
    (u : 0 ≤ m) (v : |n| ≤ 1) : 0 < z + h*(1+r*(m+n*x)) := by
  have b : h*|x| < z := by
    have t := mul_lt_mul_of_pos_right s.close f
    linarith only [mul_lt_mul_of_pos_left k s.rise,t,f]
  have t : 0 ≤ r*m := mul_nonneg s.weak u
  have c : r*(n*x) ≥ -|x| := by
    have d : |r*(n*x)| ≤ |x| := by
      rw [abs_mul,abs_mul,abs_of_nonneg s.weak]
      exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) s.mild).trans
        (mul_le_of_le_one_left (abs_nonneg _) v)
    exact (abs_le.mp d).1
  have e : -|x| ≤ 1 + r*(m+n*x) := by linarith
  linarith only [b,mul_le_mul_of_nonneg_left e s.rise.le]

theorem Foot.middle (g : Foot α a) (s : Small α h r) (p : Cut α h x)
    (q : Cut α h y) (t : x < y) :
    0 < Cell.turn (bend h r x) (bend h r y) a := by
  obtain ⟨u,v⟩ := p.range s
  obtain ⟨k,l⟩ := q.range s
  rw [chord]
  apply mul_pos (sub_pos.mpr t)
  rcases g.2 with j|j
  · exact amplitude s g.1 j (mul_pos u k).le (abs_le.mpr ⟨by linarith,by linarith⟩)
  · rw [show x*y+(1-x-y)*a.1 = (1-x)*(1-y)+(x+y-1)*(1-a.1) by ring]
    exact amplitude s g.1 j (mul_pos (sub_pos.mpr v) (sub_pos.mpr l)).le
      (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem Foot.base (g : Foot α a) (s : Small α h r) (k : Cut α h x)
    (l : 0 < Cell.turn b a (0,0)) (m : 0 < Cell.turn b a (1,0)) :
    0 < Cell.turn b a (bend h r x) := by
  obtain ⟨i,j⟩ := g.edges s k
  have e : a.2 * Cell.turn b a (bend h r x) =
      Cell.turn (bend h r x) (1,0) a * Cell.turn b a (0,0) +
      Cell.turn (0,0) (bend h r x) a * Cell.turn b a (1,0) := by
    simp [Cell.turn,det]; ring
  exact pos_of_mul_pos_right (e.symm ▸ add_pos (mul_pos j l) (mul_pos i m)) g.1.le

structure Chain (a b : V2) (α h r : ℝ) : Prop where
  upper : ∀ d, d = a ∨ d = b → 0 < d.2 ∧ ∀ x, Cut α h x →
      0 < Cell.turn (0,0) (bend h r x) d ∧ 0 < Cell.turn (bend h r x) (1,0) d ∧
      ∀ y, Cut α h y → x < y → 0 < Cell.turn (bend h r x) (bend h r y) d
  lower : a ≠ b → 0 < Cell.turn b a (0,0) ∧ 0 < Cell.turn b a (1,0) ∧
      ∀ x, Cut α h x → 0 < Cell.turn b a (bend h r x)
  contacts : ∀ x, Cut α h x → 0 < Cell.turn (0,0) (bend h r x) (1,0) ∧
      ∀ y, Cut α h y → x < y →
        0 < Cell.turn (0,0) (bend h r x) (bend h r y) ∧
        0 < Cell.turn (bend h r x) (bend h r y) (1,0) ∧
        ∀ z, Cut α h z → y < z → 0 < Cell.turn (bend h r x) (bend h r y) (bend h r z)

theorem chain (s : Small α h r) (hpos : 0 < r) (f : Foot α a) (g : Foot α b)
    (base : a = b ∨ 0 < Cell.turn b a (0,0) ∧ 0 < Cell.turn b a (1,0)) : Chain a b α h r := by
  refine ⟨fun d e => ?_,fun m => ?_,fun x k => ?_⟩
  · have u : Foot α d := e.elim (fun i => i.symm ▸ f) (fun i => i.symm ▸ g)
    exact ⟨u.1,fun _ t => ⟨(u.edges s t).1,(u.edges s t).2,fun _ l z => u.middle s t l z⟩⟩
  · obtain ⟨l,r⟩ := base.resolve_left m
    exact ⟨l,r,fun _ u => f.base s u l r⟩
  · have a := k.range s
    refine ⟨?_,fun y p t => ?_⟩
    · have e := above s.rise s.weak a.1 a.2
      simpa [Cell.turn,det] using e
    · have b := p.range s
      rw [Cell.rotate]
      exact ⟨between_low s.rise s.weak a.1 t b.2 le_rfl zero_le_one le_rfl,
        between_low s.rise s.weak a.1 t b.2 zero_le_one le_rfl le_rfl,
        fun _ _ z => bulging s.rise hpos t (.inr z)⟩

theorem Mounted.chain {C : Frame} {u v : ℝ} (m : Mounted C a b u v)
    (l : Inside (C.chart a u) α) (k : 2*|1-(C.chart b v).1| < α*(C.H-v))
    (s : Small α h r) (hpos : 0 < r) :
    Chain (C.chart a u) (C.chart b v) α h r := by
  refine WallLine.chain s hpos ⟨sub_pos.mpr m.belowA,.inl l⟩ ⟨sub_pos.mpr m.belowB,.inr k⟩ ?_
  rcases m.base with ⟨rfl,rfl⟩|t
  · exact .inl rfl
  · exact .inr t

end VertexDecision.Cap.WallLine
