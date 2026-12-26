import VertexDecision.CoreLower

noncomputable section
namespace VertexDecision.Cap.WallLine
open Flare Plane Cell Slice
open Flare.Sections (Form)

variable {C : Frame} {a b : V2} {n : V2} {c d α h r : ℝ}

def offset (C : Frame) (n : V2) (c : ℝ) (x : V2) :=
  (c-dot2 n (C.plan x))/x.2

theorem weighted (x y : V2) (a : 0 < x.2) (p : c ≤ dot2 n C.p) (q : c ≤ dot2 n C.q)
    (u : c < dot2 n C.p ∨ c < dot2 n C.q)
    (i : 0 < Cell.turn (0,0) y x) (j : 0 < Cell.turn y (1,0) x) :
    0 < dot2 n (C.plan y) - c + offset C n c x * y.2 := by
  have id : x.2*(dot2 n (C.plan y)-c+offset C n c x*y.2) =
      Cell.turn y (1,0) x * (dot2 n C.p - c) + Cell.turn (0,0) y x * (dot2 n C.q - c) := by
    unfold offset
    field_simp [a.ne']
    simp [Cell.turn,det,dot2,Frame.plan,Frame.span]
    ring
  apply pos_of_mul_pos_right _ a.le
  rw [id]
  rcases u with u|u
  · exact add_pos_of_pos_of_nonneg (mul_pos j (sub_pos.mpr u))
      (mul_nonneg i.le (sub_nonneg.mpr q))
  exact add_pos_of_nonneg_of_pos (mul_nonneg j.le (sub_nonneg.mpr p))
    (mul_pos i (sub_pos.mpr u))

theorem extend (chain : Chain a b α h r) (p : c ≤ dot2 n C.p) (q : c ≤ dot2 n C.q)
    (u : c < dot2 n C.p ∨ c < dot2 n C.q) :
    ∃ k : ℝ, 0 ≤ k ∧
      (∀ x, x = a ∨ x = b → 0 ≤ dot2 n (C.plan x)-c+k*x.2) ∧
      ∀ t, Cut α h t → c < dot2 n (C.plan (bend h r t)) →
        0 < dot2 n (C.plan (bend h r t))-c+k*(bend h r t).2 := by
  let k := max 0 (max (offset C n c a) (offset C n c b))
  refine ⟨k,le_max_left _ _,?_,?_⟩
  · intro x e
    have l : offset C n c x ≤ k := by
      apply le_max_of_le_right
      rcases e with rfl|rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    linarith [(div_le_iff₀ (chain.upper x e).1).mp l]
  intro t cut y
  have d : k = 0 ∨ k = offset C n c a ∨ k = offset C n c b := by
    rcases max_choice 0 (max (offset C n c a) (offset C n c b)) with j|j
    · exact .inl j
    exact .inr ((max_choice _ _).imp (j.trans ·) (j.trans ·))
  rcases d with e|e|e
  · rw [e,zero_mul,add_zero]; exact sub_pos.mpr y
  · rw [e]
    obtain ⟨g,l⟩ := chain.upper a (.inl rfl)
    exact weighted _ _ g p q u (l t cut).1 (l t cut).2.1
  · rw [e]
    obtain ⟨g,l⟩ := chain.upper b (.inr rfl)
    exact weighted _ _ g p q u (l t cut).1 (l t cut).2.1

theorem top_half {F : V3 → Prop} {x : V3} (l : Form) (H : ℝ)
    (v : ∀ y, F y → 0 ≤ l.atPt y ∧ (l.atPt y = 0 → y.2.2 ≤ H))
    (t : Hull F x) (p : H < x.2.2) : 0 < l.atPt x := by
  obtain ⟨low,z⟩ := Hull.high (q := fun y => y.2.2 ≤ H) l v t
  refine low.lt_of_ne fun eq => ?_
  have h : Hull (fun y => y.2.2 ≤ H) x := z eq.symm
  let test : Form := ⟨0,0,1,-H⟩
  have m : ∀ y, y.2.2 ≤ H → test.atPt y ≤ 0 := by
    intro y a
    simp [test,Form.atPt]
    linarith
  have q := Hull.low test m h
  simp [test,Form.atPt] at q
  linarith

theorem test_high {F : V3 → Prop} {x : V3} (chain : Chain a b α h r)
    (dp : 0 < d) (p : c ≤ dot2 n C.p) (q : c ≤ dot2 n C.q)
    (u : c < dot2 n C.p ∨ c < dot2 n C.q)
    (f : ∀ y, F y → ∃ z,
      (z = a ∨ z = b ∨ z = (0,0) ∨ z = (1,0) ∨
       ∃ t, Cut α h t ∧ z = bend h r t ∧ c < dot2 n (C.plan z)) ∧ C.position d z = y)
    (t : Hull F x) (e : C.H < x.2.2) : c < dot2 n (recover d x) := by
  obtain ⟨k,m,low,top⟩ := extend chain p q u
  let l : Form := ⟨n.1,n.2*d⁻¹,-k,k*C.H-c⟩
  have eval (y : V3) : l.atPt y = dot2 n (recover d y)-c+k*(C.H-y.2.2) := by
    simp [l,Form.atPt,dot2,recover,squeeze,Separation.xy]
    ring
  have value (z) : l.atPt (C.position d z) = dot2 n (C.plan z)-c+k*z.2 := by
    rw [eval]
    change dot2 n (squeeze d⁻¹ (squeeze d (C.plan z))) - c + k*(C.H-(C.H-z.2)) = _
    rw [unsqueeze dp,sub_sub_cancel]
  have result : 0 < l.atPt x := by
    apply top_half l C.H _ t e
    intro y a'
    obtain ⟨z,b',rfl⟩ := f y a'
    rw [value]
    change _ ∧ (_ → C.H-z.2 ≤ C.H)
    rcases b' with rfl|rfl|rfl|rfl|⟨t',j,rfl,w⟩
    · exact ⟨low _ (.inl rfl),fun _ => sub_le_self _ (chain.upper _ (.inl rfl)).1.le⟩
    · exact ⟨low _ (.inr rfl),fun _ => sub_le_self _ (chain.upper _ (.inr rfl)).1.le⟩
    · simp [Frame.home,sub_nonneg.mpr p]
    · simp [Frame.away,sub_nonneg.mpr q]
    have s := top _ j w
    exact ⟨s.le,fun hn => (s.ne' hn).elim⟩
  rw [eval] at result
  have z := mul_nonpos_of_nonneg_of_nonpos m (sub_nonpos.mpr e.le)
  linarith

end VertexDecision.Cap.WallLine
