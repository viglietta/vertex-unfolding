import VertexDecision.DiskStrictPath

noncomputable section
namespace VertexDecision.DiskStrict
open Flare Branches DiskArms

variable {A B P Q : V3} {M t : ℝ} {g : V3 → V2}

theorem strong_angle {a b : V3} (r : Arms (theta M) (scale t) a b)
    (big : 10000 ≤ M) (tp : 0 < t) :
    dot3 a b < -(14*M*t)*t := by
  have mp : 0 < M := by linarith only [big]
  have left := r.left
  have right := r.right
  unfold theta scale at left right
  rw [div_mul_eq_mul_div,le_div_iff₀ mp] at left right
  have x : M*t/8 ≤ -a.1 := by linarith only [left,mul_pos mp tp]
  have y : M*t/8 ≤ b.1 := by linarith only [right,mul_pos mp tp]
  have m := mul_le_mul x y (by positivity) (le_trans (by positivity) x)
  have n := mul_le_mul r.transverse.1 r.transverse.2 (abs_nonneg _) (by unfold scale; positivity)
  rw [← abs_mul] at n
  have f := mul_le_mul r.high.1 r.high.2 (le_trans (by unfold scale; positivity) r.low.2)
    (by unfold scale; positivity)
  unfold scale at n f
  unfold dot3
  have w := mul_le_mul_of_nonneg_right big (sq_nonneg t)
  have l := mul_le_mul_of_nonneg_right big (show 0 ≤ M*t^2 by positivity)
  linarith only [l,w,m,n,le_abs_self (a.2.1*b.2.1),f,sq_pos_of_pos tp]

theorem ray_sq (r : Ray M t P A) (big : 10000 ≤ M) (tp : 0 < t) :
    sq3 (A-P) < (7*M*t)^2 := by
  obtain ⟨x,y,z⟩ := ray_size r big tp
  have mp : 0 < M := by linarith only [big]
  have sq {a b : ℝ} (j : |a| ≤ b) : a^2 ≤ b^2 :=
    sq_le_sq' (abs_le.mp j).1 (abs_le.mp j).2
  simp only [sq3,dot3,Prod.fst_sub,Prod.snd_sub]
  linarith only [sq x,sq y,sq z,sq_pos_of_pos (mul_pos mp tp)]

structure Margin (M t : ℝ) (a b x : V2) : Prop where
  left : a.1+t < x.1
  right : x.1+t < b.1
  rise : a.2+3*t/8 < x.2
  high : x.2 < a.2+7*M*t

theorem Panel.margin (f : Panel P Q A B t g) (big : 10000 ≤ M) (tp : 0 < t)
    (r : Ray M t P A) (s : Ray M t P B)
    (angle : dot3 (A-P) (B-P) < -(14*M*t)*t) :
    Margin M t (g A) (g B) (g P) := by
  have atA : lateralPanel P Q A B A := .inr (.inr (.inl rfl))
  have atB : lateralPanel P Q A B B := .inr (.inr (.inr rfl))
  have atP : lateralPanel P Q A B P := .inl rfl
  have ab := f.rigid B A atB atA
  have ap := f.rigid A P atA atP
  have bp := f.rigid B P atB atP
  have m := f.inside P (.inl rfl)
  have mp : 0 < M := by linarith only [big]
  have width : (g B).1-(g A).1 < 14*M*t := by
    have y := ab.trans_lt (ray_base r s big tp)
    simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub,f.horizontal,sub_self] at y
    apply (sq_lt_sq₀ (sub_nonneg.mpr f.forward.le) (by positivity)).mp
    linarith only [y]
  have prod : 14*M*t*t < ((g P).1-(g A).1)*((g B).1-(g P).1) := by
    simp only [sq2,dot2,sq3,dot3,Prod.fst_sub,Prod.snd_sub,f.horizontal] at ab ap bp angle
    linarith only [ab,ap,bp,angle,sq_nonneg ((g B).2-(g P).2)]
  refine ⟨?_,?_,m.2.2,?_⟩
  · by_contra! small
    have l : (g P).1-(g A).1 ≤ t := by linarith only [small]
    have h : (g B).1-(g P).1 ≤ 14*M*t := by linarith only [width,m.1]
    exact prod.not_ge ((mul_le_mul l h (sub_nonneg.mpr m.2.1.le) tp.le).trans_eq (mul_comm _ _))
  · by_contra! small
    have l : (g P).1-(g A).1 ≤ 14*M*t := by linarith only [width,m.2.1]
    have h : (g B).1-(g P).1 ≤ t := by linarith only [small]
    exact prod.not_ge (mul_le_mul l h (sub_nonneg.mpr m.2.1.le) (by positivity))
  have y := ap.trans_lt (ray_sq r big tp)
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at y
  have h : ((g P).2-(g A).2)^2 < (7*M*t)^2 := by
    linarith only [y,sq_nonneg ((g A).1-(g P).1)]
  have pos : 0 ≤ (g P).2-(g A).2 := by linarith only [m.2.2,tp]
  linarith only [(sq_lt_sq₀ pos (by positivity)).mp h]

end VertexDecision.DiskStrict

namespace VertexDecision.DiskSection
open Flare DiskStrict DiskArms DiskMap

variable {F D : Type} {M q B : ℝ} {walls : F → V3 → Prop}
    {rim : D → Fin 3 → V3} {rank : D → ℝ} {b : Batch D}

def Batch.MarginAt (b : Batch D) (M : ℝ) (d : D) :=
  ∀ i (g : V3 → V2),
    DiskStrict.Panel ((b.chart d).foot i) ((b.chart d).foot (next i))
      (b.low d i) (b.high d i) (b.t d) g →
    Margin M (b.t d) (g (b.low d i)) (g (b.high d i)) (g ((b.chart d).foot i))

theorem Batch.Valid.margins (valid : b.Valid M q walls rim rank) (frame : Frames walls rim)
    (bp : 0 < B) (small : ∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ B^2)
    (d : D) (far : 2*M*B ≤ b.t d) : b.MarginAt M d := by
  intro i g panel
  let c := b.chart d
  have h (j) : Nearby (b.t d) (c.foot j) (c.foot i) := by
    have e : c.foot i = rim d (b.sort d (orig i)) := by
      rw [c.foot_eq,show c.anchor = rim d ∘ b.sort d from (valid.ready d).exact]
      rfl
    rw [e]
    exact valid.broad frame bp small far j (b.sort d (orig i))
  have eq : c.M = M := (valid.ready d).scale
  rw [← eq]
  rcases (valid.ready d).valid.near i (c.foot i) (h i) (h (next i)) with ⟨l,r⟩|⟨l,r⟩
  · exact panel.margin c.big (valid.positive d) l.ray r.ray
      (strong_angle (arms l r c.big (valid.positive d)) c.big (valid.positive d))
  · refine panel.margin c.big (valid.positive d) r.ray l.ray ?_
    rw [show ∀ a b, dot3 a b = dot3 b a from fun a b => by simp [dot3,mul_comm]]
    exact strong_angle (arms l r c.big (valid.positive d)) c.big (valid.positive d)

end VertexDecision.DiskSection
