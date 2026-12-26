import VertexDecision.Socket
import VertexDecision.Array

noncomputable section
namespace VertexDecision.Socket
open Flare

def Test (x y h : ℝ) :=
  let l : V2 := (-x,-100-y)
  ∃ d a b : V2, sq2 d = 10000 + h^2 ∧ sq2 a = 1/25 ∧ sq2 b = 1/25 ∧ dot2 a b = 0 ∧
    (∀ t : ℝ, 0 < t → t < 1 →
      ¬ jaws (1/10000000) 1 (t • d) ∧ ¬ beam (t • d) ∧ ¬ jaws 1 (1/2) (l + t • d)) ∧
    (∀ q, OpenTriangle (l+d) (l+d+a) (l+d+b) q → ¬ jaws 1 (1/2) q)

private theorem outside {w h : ℝ} {p : V2}
    (bad : ∀ s : ℝ, s = -1 ∨ s = 1 →
      p.2 < -2*s*p.1 ∨ h*s*p.1 < w*p.2)
    (hw : 0 < w) (hh : 0 < h) : ¬ jaws w h p := by
  rintro ⟨s,u,v,hs,hu,hv,_,rfl⟩
  specialize bad s hs
  rcases hs with rfl|rfl <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at bad <;>
    rcases bad with z|z <;> nlinarith [mul_nonneg hu hw.le,mul_nonneg hu hh.le,
      mul_nonneg hv hw.le,mul_nonneg hv hh.le]

theorem test_iff {x y h : ℝ} (hx : |x| ≤ 1/10000000)
    (hy : |y| ≤ 1/10000) (hh : |h| ≤ 1/1000) :
    Test x y h ↔ x^2 + (100+y)^2 = 10000 + h^2 := by
  let l : V2 := (-x,-100-y)
  obtain ⟨x1,x2⟩ := abs_le.mp hx
  obtain ⟨y1,y2⟩ := abs_le.mp hy
  constructor
  · rintro ⟨d,a,b,len,ha,hb,hab,diag,pend⟩
    have hh' := sq_le_sq.mpr (hh.trans (le_abs_self _))
    have eq := socket (l := l) (d := d) (a := a) (b := b)
      (by simp only [l,abs_le]; constructor <;> linarith)
      (by simp only [l,abs_le]; constructor <;> linarith)
      (by nlinarith) (by linarith) ha hb hab diag pend
    have i := congrArg Prod.fst eq
    have j := congrArg Prod.snd eq
    simp only [l,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at i j
    rw [← len]
    unfold sq2 dot2
    rw [show d.1 = x by linarith,show d.2 = 100+y by linarith]
    ring
  · intro len
    let d : V2 := (x,100+y)
    let a : V2 := (4/25,3/25)
    let b : V2 := (-3/25,4/25)
    refine ⟨d,a,b,by simp only [sq2,dot2,d]; linarith,
      by norm_num [a,sq2,dot2], by norm_num [b,sq2,dot2], by norm_num [a,b,dot2],?_,?_⟩
    · intro t ht hu
      refine ⟨outside ?_ (by norm_num) (by norm_num),?_,outside ?_ (by norm_num) (by norm_num)⟩
      · intro s hs
        right
        simp only [d,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
        rcases hs with rfl|rfl <;> nlinarith
      · unfold beam
        simp only [d,Prod.smul_snd,smul_eq_mul]
        intro e
        nlinarith [e.1]
      · intro s hs
        left
        simp only [d,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
        rcases hs with rfl|rfl <;>
          nlinarith [mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr x2),
            mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr x1),
            mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr y1)]
    · rintro q ⟨u,v,h1,h2,_,rfl⟩
      apply outside _ (by norm_num) (by norm_num)
      intro s hs
      right
      rcases hs with rfl|rfl <;>
        simp only [d,a,b,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
          Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> linarith

end VertexDecision.Socket

namespace VertexDecision.Array
open Socket

variable {V I : Type}

def Equation.mechanism (k : ℝ) (u v : V → ℝ) (z : Block) : Equation V → Prop
  | .one i => u i = k
  | .add i j l => z.a = v i ∧ z.b = v j ∧ z.r = u l ∧ z.a + z.b = z.r
  | .inv i j => z.r = u i ∧ z.c = v j ∧ z.a + z.b = z.r ∧ z.a = z.s ∧
    z.b + z.c = z.s ∧ Socket.Test z.a z.t k ∧ Socket.Test z.b z.t 0

def Mechanism (E : I → Equation V) (k : ℝ) (x y : Axis V I → ℝ) :=
  (∀ i, k/2 ≤ x (.inl i) ∧ x (.inl i) ≤ 2*k ∧ x (.inl i) = y (.inl i)) ∧
    (∀ i, |x i| ≤ 1/10000000 ∧ |y i| ≤ 1/10000000) ∧
    ∀ j, (E j).mechanism k (x ∘ Sum.inl) (y ∘ Sum.inl) (blockAt x y j)

theorem mechanical_iff (E : I → Equation V) {k : ℝ}
    (hk : 0 < k) (tiny : k ≤ 1/100000000) :
    Satisfiable E ↔ ∃ x y, Mechanism E k x y := by
  have test (x y : Axis V I → ℝ) (b : ∀ i, |x i| ≤ 1/10000000 ∧ |y i| ≤ 1/10000000)
      (j : I) : (E j).mechanism k (x ∘ Sum.inl) (y ∘ Sum.inl) (blockAt x y j) ↔
      (E j).test k (x ∘ Sum.inl) (y ∘ Sum.inl) (blockAt x y j) := by
    cases E j with
    | one => rfl
    | add => rfl
    | inv =>
      have p : |(blockAt x y j).t| ≤ 1/10000 :=
        (b (.inr (j,2))).2.trans (by norm_num)
      have q : |k| ≤ 1/1000 := by rw [abs_of_pos hk]; linarith
      have c : |(blockAt x y j).a| ≤ 1/10000000 := (b (.inr (j,0))).1
      have d : |(blockAt x y j).b| ≤ 1/10000000 := (b (.inr (j,1))).1
      simp only [Equation.mechanism, Equation.test, bars,test_iff c p q,
        test_iff d p (show |(0:ℝ)| ≤ 1/1000 by norm_num)]
      norm_num
  constructor
  · intro sat
    obtain ⟨x,y,⟨lim,eqs⟩,b⟩ := encode hk (by linarith) sat
    have small (i) : |x i| ≤ 1/10000000 ∧ |y i| ≤ 1/10000000 :=
      ⟨(b i).1.trans (by linarith),(b i).2.trans (by linarith)⟩
    exact ⟨x,y,lim,small,fun j => (test x y small j).mpr (eqs j)⟩
  · rintro ⟨x,y,lim,small,eqs⟩
    exact decode (x := x) (y := y) hk ⟨lim,fun j => (test x y small j).mp (eqs j)⟩

end VertexDecision.Array
