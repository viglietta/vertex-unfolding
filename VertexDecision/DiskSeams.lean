import VertexDecision.DiskClearance

noncomputable section
namespace VertexDecision.DiskSection.Chart

open Flare DiskMap DiskArms
open Flare.Sections (Form)

variable (c : Chart) {q : ℝ}

def vary (u : ℝ) : Chart := { c with drift := u }

def normal (l : Form) (i : Index) (u : ℝ) :=
  (l.a+l.c*c.g.1)*(c.sign*c.vx i) + (l.b+l.c*c.g.2)*((c.vary u).vy i) + l.c

theorem normal_eval (l : Form) (i : Index) (t u : ℝ) :
    l.atPt ((c.vary u).point t i) = l.atPt (c.foot i)+t*c.normal l i u := by
  simp only [point,rate,velocity,vary,normal,Form.atPt,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  change l.a*((c.foot i).1+t*(c.sign*c.vx i)) +
    l.b*((c.foot i).2.1+t*((c.vary u).vy i)) +
    l.c*((c.foot i).2.2+t*(1+c.g.1*(c.sign*c.vx i)+c.g.2*(c.vary u).vy i)) + l.d = _
  ring!

theorem feet_change (i : Index) (e : changing i) :
    (c.foot (next i)).1 ≠ (c.foot i).1 := by
  have ng : c.gap i ≠ 0 := by
    intro z
    have p := c.foot_gap i
    rw [z,zero_smul,sub_eq_zero,c.foot_eq,c.foot_eq] at p
    exact e (c.anchor_injective p.symm)
  have h := congrArg Prod.fst (c.foot_gap i)
  change (c.foot (next i)).1-(c.foot i).1 =
    c.gap i*((c.rate (next i)).1-(c.rate i).1) at h
  exact sub_ne_zero.mp (h.symm ▸ mul_ne_zero ng (sub_ne_zero.mpr (c.rate_change i)))

theorem normal_injective (i : Index) (e : changing i) (l : Form)
    (a : l.atPt (c.foot i) = 0) (b : l.atPt (c.foot (next i)) = 0)
    (nz : ∃ p, l.atPt p ≠ 0) {u v : ℝ}
    (hu : c.normal l i u = 0) (hv : c.normal l i v = 0) : u = v := by
  by_contra ne
  have y : l.b+l.c*c.g.2 = 0 := by
    apply (mul_eq_zero.mp (show (l.b+l.c*c.g.2)*(u-v) = 0 from ?_)).resolve_right
      (sub_ne_zero.mpr ne)
    unfold normal vy at hu hv
    change (l.a + l.c*c.g.1)*(c.sign*c.vx i) + (l.b+l.c*c.g.2)*
      (u+c.slope*c.vx i+c.μ*c.M*((node i).y+(node i).rise*c.h)/3000)+l.c = 0 at hu
    change (l.a + l.c*c.g.1)*(c.sign*c.vx i) + (l.b+l.c*c.g.2)*
      (v+c.slope*c.vx i+c.μ*c.M*((node i).y+(node i).rise*c.h)/3000)+l.c = 0 at hv
    linear_combination hu - hv
  have x : l.a+l.c*c.g.1 = 0 := by
    apply (mul_eq_zero.mp (show (l.a+l.c*c.g.1)*((c.foot (next i)).1-(c.foot i).1) = 0
      from ?_)).resolve_right (sub_ne_zero.mpr (c.feet_change i e))
    have p := c.level_foot i
    have r := c.level_foot (next i)
    unfold level at p r
    simp only [Form.atPt] at p r a b
    linear_combination b - a - l.c*r + l.c*p -
      ((c.foot (next i)).2.1-(c.foot i).2.1)*y
  simp only [normal,y,x,zero_mul,zero_add] at hu
  simp only [hu,zero_mul,add_zero] at x y
  obtain ⟨p,n⟩ := nz
  apply n
  simpa only [Form.atPt,x,y,hu,zero_mul,zero_add] using a

def seamIndex : Fin 3 → Index
  | 0 => 8
  | 1 => 17
  | _ => 27

theorem seams : ∀ i, changing i ↔ ∃ k, i = seamIndex k := by
  intro i
  unfold changing
  rw [trapezoids]
  constructor
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨k,rfl⟩
    fin_cases k <;> decide

def trial (q : ℝ) (k : Fin 4) := c.drift + k.val/(60*q)

theorem trial_good (qp : 0 < q) (l : Index → Form)
    (a : ∀ i, changing i → (l i).atPt (c.foot i) = 0)
    (b : ∀ i, changing i → (l i).atPt (c.foot (next i)) = 0)
    (nz : ∀ i, changing i → ∃ p, (l i).atPt p ≠ 0) :
    ∃ j, ∀ i, changing i → c.normal (l i) i (c.trial q j) ≠ 0 := by
  by_contra bad
  have pick (j : Fin 4) : ∃ k : Fin 3,
      c.normal (l (seamIndex k)) (seamIndex k) (c.trial q j) = 0 := by
    by_contra! h
    apply bad
    refine ⟨j,?_⟩
    intro i e
    obtain ⟨k,rfl⟩ := (seams i).mp e
    exact h k
  choose f h using pick
  have inj : Function.Injective f := by
    intro j k jk
    have hj := h j
    rw [jk] at hj
    have e := (seams _).mpr ⟨f k,rfl⟩
    have eq := c.normal_injective _ e _ (a _ e) (b _ e) (nz _ e) hj (h k)
    unfold trial at eq
    have hval := (div_left_inj₀ (show 60*q ≠ 0 by positivity)).mp (add_left_cancel eq)
    exact Fin.ext (Nat.cast_injective hval)
  have no := Fintype.card_le_of_injective f inj
  simp at no

variable {c}

theorem Valid.trial (ok : c.Valid q) (mid : |c.drift| ≤ 1/2) (j : Fin 4) :
    (c.vary (c.trial q j)).Valid q ∧ 20*q*|c.trial q j-c.drift| ≤ 1 := by
  have qp : 0 < q := by linarith only [ok.many]
  have small : 20*q*|c.trial q j-c.drift| ≤ 1 := by
    rw [Chart.trial,add_sub_cancel_left,abs_of_nonneg (by positivity)]
    have h : (j.val : ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
    have e := div_mul_cancel₀ (j.val : ℝ) (show 60*q ≠ 0 by positivity)
    linarith only [e,h]
  refine ⟨⟨ok.many,?_,ok.base,ok.middle,ok.shear⟩,small⟩
  change |c.trial q j| ≤ 3/4
  have v := mul_le_mul_of_nonneg_right ok.many (abs_nonneg (c.trial q j-c.drift))
  have a := abs_add_le (c.trial q j-c.drift) c.drift
  rw [sub_add_cancel] at a
  linarith only [small,mid,v,a]

theorem Valid.fit (ok : c.Valid q) (mid : |c.drift| ≤ 1/2) (wall : Index → V3 → Prop)
    (feet : ∀ i, changing i → wall i (c.foot i) ∧ wall i (c.foot (next i)))
    (planes : ∀ i, changing i → ∃ l : Form, (∀ x, wall i x → l.atPt x = 0) ∧
      ∃ x, l.atPt x ≠ 0) :
    ∃ j : Fin 4, let d := c.vary (c.trial q j)
      d.Valid q ∧ 20*q*|d.drift-c.drift| ≤ 1 ∧
      ∀ i, changing i → ∀ t, 0 < t → ∀ W, Across (wall i) (d.panel t W (side i)) := by
  classical
  let _ : Nonempty Form := ⟨⟨0,0,0,0⟩⟩
  choose! l plane nz using planes
  have a (i) (e : changing i) := plane i e _ (feet i e).1
  have b (i) (e : changing i) := plane i e _ (feet i e).2
  obtain ⟨j,safe⟩ := c.trial_good (by linarith only [ok.many] : 0 < q) l a b nz
  have good := ok.trial mid j
  refine ⟨j,good.1,good.2,?_⟩
  intro i e t tp W
  refine ⟨l i,plane i e,(c.vary (c.trial q j)).point t i,.inr (.inr (.inl rfl)),?_⟩
  rw [normal_eval,a i e,zero_add]
  exact mul_ne_zero tp.ne' (safe i e)

end VertexDecision.DiskSection.Chart
