import VertexDecision.RimSupport

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Separation Filter DiskSection _root_.Topology

variable {M q : ℝ} {u : Fin 3 → V3} {g : V2}

variable {f : Frame} {t : Cuts} {r : Rates} {d : ℝ}

def Frame.Raised (f : Frame) :=
  ∀ l : Form, 0 < l.atPt f.A → 0 < l.atPt f.B → 0 < l.atPt f.C →
    0 ≤ l.c → 0 < l.atPt f.D

theorem Frame.raised {x y : Depth} {z : ℝ}
    (a : f.A.2.2 ≤ z) (b : f.B.2.2 ≤ z) (c : f.C.2.2 ≤ z)
    (e : f.D = ((mix (mix f.A f.B x.val) f.C y.val).1,
      (mix (mix f.A f.B x.val) f.C y.val).2.1,z)) : f.Raised := by
  intro l p q s h
  have step {A B : V3} (u : Depth) (ap : 0 < l.atPt A) (bp : 0 < l.atPt B)
      (ah : A.2.2 ≤ z) (bh : B.2.2 ≤ z) :
      0 < l.atPt (mix A B u.val) ∧ (mix A B u.val).2.2 ≤ z := by
    constructor
    · rw [mix_eval]
      exact add_pos (mul_pos u.rest ap) (mul_pos u.lo bp)
    · simp only [mix,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_left ah u.rest.le,mul_le_mul_of_nonneg_left bh u.lo.le]
  obtain ⟨u,v⟩ := step x p q a b
  obtain ⟨k,m⟩ := step y u s v c
  rw [e]
  unfold Form.atPt at k ⊢
  linarith only [k,mul_le_mul_of_nonneg_left m h]

theorem Frame.rim_down (high : f.Raised) (short : Short r d) (m : Row)
    (l : Form) (p : ∀ x, Fits l (f.tip t r d x) (contains (.inr m) x)) :
    l.c < 0 := by
  by_contra! h
  have apex := high l ((p (.inl 0)).2 (by simp [contains,base]))
    ((p (.inl 1)).2 (by simp [contains,base]))
    ((p (.inl 2)).2 (by simp [contains,base])) h
  have k := tip_positive (f := f) (t := t) (l := l)
    ((p (.inl 0)).2 (by simp [contains,base])).le
    ((p (.inl 1)).2 (by simp [contains,base])).le
    ((p (.inl 2)).2 (by simp [contains,base])).le apex short m 0
  exact k.ne' ((p _).1 rfl)

theorem Frame.screen (high : f.Raised) (short : Short r d)
    (cert : Certified (f.tip t r d)) (mp : 0 < M) (qp : 1 ≤ q)
    (k m : Row) (ok : Ready M q (fun i => f.tip t r d (.inr (m,i))) g) :
    Screen M {x | cells (f.tip t r d) k x}
      (Set.range (fun i => f.tip t r d (.inr (m,i)))) := by
  obtain ⟨l,lp⟩ := cert.planes (.inr m)
  obtain ⟨b,bp⟩ := cert.planes (label k)
  obtain ⟨s,sp,down,sh⟩ := tilt_small mp qp ok l b (rim_down high short m l lp)
    (fun i => (lp (.inr (m,i))).1 rfl)
  refine ⟨_,sh,?_,?_⟩
  · rintro _ ⟨x,u,rfl⟩
    rw [ratio_eval,Chart.combine_eval,(bp x).1 ((incidence k x).mpr u),mul_zero,add_zero,add_zero]
    apply div_nonpos_of_nonneg_of_nonpos _ down.le
    by_cases e : contains (.inr m) x
    · exact ((lp x).1 e).ge
    exact ((lp x).2 e).le
  · rintro _ ⟨i,rfl⟩
    let x : Socket := .inr (m,i)
    rw [ratio_eval,Chart.combine_eval,(lp x).1 rfl,zero_add,add_zero]
    by_cases e : contains (label k) x
    · rw [(bp x).1 e,mul_zero,zero_div]
      exact ⟨le_rfl,fun _ => ⟨x,(incidence k x).mp e,rfl⟩⟩
    have j := div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos sp) ((bp x).2 e)) down
    exact ⟨j.le,fun eq => (j.ne' eq).elim⟩

end VertexDecision.Cap.Patch
