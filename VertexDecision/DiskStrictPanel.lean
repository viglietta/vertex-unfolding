import VertexDecision.DiskStrictMetric

noncomputable section
namespace VertexDecision.DiskStrict
open Flare Branches DiskArms

theorem wide_rim {θ L : ℝ} {a b : V3} (arms : Arms θ L a b)
    (s : 0 < θ) (t : θ ≤ 1/10) (p : 0 < L) : dot3 a b < 0 := by
  have left : 0 < -a.1 := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) arms.left) s.le
  have right : 0 < b.1 := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) arms.right) s.le
  have x : 400*L ≤ -a.1 := by linarith only [arms.left,mul_le_mul_of_nonneg_right t left.le]
  have y : 400*L ≤ b.1 := by linarith only [arms.right,mul_le_mul_of_nonneg_right t right.le]
  have m := mul_le_mul x y (by positivity) left.le
  have n := mul_le_mul arms.transverse.1 arms.transverse.2 (abs_nonneg _) (by positivity)
  rw [← abs_mul] at n
  have f := mul_le_mul arms.high.1 arms.high.2 (p.le.trans arms.low.2) (by positivity)
  unfold dot3
  linarith only [m,n,le_abs_self (a.2.1*b.2.1),f,sq_pos_of_pos p]

def lateralPanel (P Q A C : V3) (x : V3) := x = P ∨ x = Q ∨ x = A ∨ x = C

structure Panel (P Q A C : V3) (t : ℝ) (g : V3 → V2) : Prop where
  rigid : ∀ x y, lateralPanel P Q A C x → lateralPanel P Q A C y →
    sq2 (g x-g y) = sq3 (x-y)
  horizontal : (g A).2 = (g C).2
  forward : (g A).1 < (g C).1
  inside : ∀ X, X = P ∨ X = Q →
    (g A).1 < (g X).1 ∧ (g X).1 < (g C).1 ∧ (g A).2+3*t/8 < (g X).2

variable {A C P Q : V3} {a c : V2} {M t : ℝ}

theorem place_panel (flat : FlatPanel P A C (scale t) (tilt M) a c)
    (qa : Q ≠ A) (qc : Q ≠ C) (k : ℝ) (gap : Q-P = k • (C-A))
    (test : ∀ X, X = P ∨ X = Q → dot3 (A-X) (C-X) < 0) (right : Bool) (p : V2) :
    ∃ g : V3 → V2, Panel P Q A C t g ∧ g (if right then C else A) = p := by
  obtain ⟨f,fp,fq,fa,fc,fr⟩ := flat.trapezoid qa qc k gap
  let z := f (if right then C else A)
  let g := fun x => (p.1+(f x).2-z.2,p.2-(f x).1+z.1)
  have rigid (x y) (hx : lateralPanel P Q A C x) (hy : lateralPanel P Q A C y) :
      sq2 (g x-g y) = sq3 (x-y) := by
    rw [← fr x y hx hy]
    simp only [g,sq2,dot2,Prod.fst_sub,Prod.snd_sub]
    ring
  have level : (g A).2 = (g C).2 := by simp only [g,fa,fc,flat.vertical]
  have forward : (g A).1 < (g C).1 := by simpa [g,fa,fc] using flat.upper
  have atA : lateralPanel P Q A C A := .inr (.inr (.inl rfl))
  have atC : lateralPanel P Q A C C := .inr (.inr (.inr rfl))
  refine ⟨g,⟨rigid,level,forward,?_⟩,by simp [g,z]⟩
  intro X atX
  have mem : lateralPanel P Q A C X := atX.imp_right (fun h => .inl h)
  have dot : dot2 (g A-g X) (g C-g X) < 0 := by
    have ac := rigid C A atC atA
    have ax := rigid A X atA mem
    have cx := rigid C X atC mem
    have e := test X atX
    simp only [sq2,sq3,dot2,dot3,Prod.fst_sub,Prod.snd_sub] at ac ax cx e ⊢
    linarith only [ac,ax,cx,e]
  have neg : ((g A).1-(g X).1)*((g C).1-(g X).1) < 0 := by
    simp only [dot2,Prod.fst_sub,Prod.snd_sub,level] at dot
    linarith only [dot,sq_nonneg ((g C).2-(g X).2)]
  refine ⟨?_,?_,?_⟩
  · by_contra! bad
    exact neg.not_ge (mul_nonneg (sub_nonneg.mpr bad) (sub_nonneg.mpr (bad.trans forward.le)))
  · by_contra! bad
    exact neg.not_ge (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (forward.le.trans bad)) (sub_nonpos.mpr bad))
  have lift := flat.rise
  unfold scale at lift
  rcases atX with rfl|rfl <;>
    simp only [g,fa,fp,fq,Prod.fst_zero,Prod.smul_fst,Prod.fst_sub,flat.vertical,sub_self,
      smul_eq_mul,mul_zero] <;> linarith only [lift]

end VertexDecision.DiskStrict

namespace VertexDecision.DiskSection.Batch.Valid
open Flare Branches DiskStrict DiskArms DiskMap

variable {F D : Type} {M q B : ℝ} {walls : F → V3 → Prop}
    {rim : D → Fin 3 → V3} {rank : D → ℝ} {b : Batch D}

theorem horizontal (valid : b.Valid M q walls rim rank) (frame : Frames walls rim)
    (bp : 0 < B) (small : ∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ B^2)
    (d : D) (far : 2*M*B ≤ b.t d)
    (i : Index) (right : Bool) (p : V2) :
    ∃ g : V3 → V2,
      DiskStrict.Panel ((b.chart d).foot i) ((b.chart d).foot (next i)) (b.low d i)
        (b.high d i) (b.t d) g ∧ g (if right then b.high d i else b.low d i) = p := by
  let c := b.chart d
  let t := b.t d
  have tp := valid.positive d
  have ok := (valid.ready d).valid
  have close (j u : Index) : Nearby t (c.foot j) (c.foot u) := by
    have g := valid.broad frame bp small far j (b.sort d (orig u))
    have e : c.foot u = rim d (b.sort d (orig u)) := by
      rw [c.foot_eq,show c.anchor = rim d ∘ b.sort d from (valid.ready d).exact]
      rfl
    rw [e]
    exact g
  have test (u : Index) : dot3 (c.point t i-c.foot u) (c.point t (next i)-c.foot u) < 0 := by
    have s := theta_range c.big
    have l : 0 < scale t := by unfold scale t; positivity
    rcases ok.near i (c.foot u) (close i u) (close (next i) u) with ⟨a,b⟩|⟨a,b⟩
    · exact wide_rim (arms a b c.big tp) s.1 s.2 l
    · rw [show ∀ a b, dot3 a b = dot3 b a from fun a b => by simp [dot3,mul_comm]]
      exact wide_rim (arms a b c.big tp) s.1 s.2 l
  let k := c.gap i/(c.gap i+t)
  have eq : c.foot (next i)-c.foot i = k • (c.point t (next i)-c.point t i) := by
    have z := add_pos_of_nonneg_of_pos (c.gap_nonnegative i) tp
    unfold k
    rw [c.foot_gap,c.point_gap,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ z.ne']
  have ne (j : Index) : c.foot (next i) ≠ c.point t j := by
    intro e
    have y := congrArg c.level.atPt e
    rw [c.level_foot,c.level_point] at y
    exact tp.ne y
  obtain ⟨a,g,h⟩ := ok.flat tp i (c.foot i) (close i i) (close (next i) i)
  exact place_panel h (ne _) (ne _) k eq (fun _ x => x.elim (fun e => e.symm ▸ test i)
    (fun e => e.symm ▸ test (next i))) right p

end VertexDecision.DiskSection.Batch.Valid
