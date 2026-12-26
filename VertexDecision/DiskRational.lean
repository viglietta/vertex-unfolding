import VertexDecision.DiskSurface
import VertexDecision.Integer
import Mathlib.Algebra.Field.Subfield.Basic

noncomputable section
namespace VertexDecision.DiskSection
open Flare

def Over (K : Subfield ℝ) (x : V3) := x.1 ∈ K ∧ x.2.1 ∈ K ∧ x.2.2 ∈ K
def rationals := (Rat.castHom ℝ).fieldRange

namespace Chart

structure Defined (K : Subfield ℝ) (c : Chart) : Prop where
  feet : ∀ i, Over K (c.anchor i)
  scale : c.M ∈ K
  bias : c.drift ∈ K

variable {K : Subfield ℝ} {c : Chart}

theorem Defined.sign (_h : c.Defined K) : c.sign ∈ K := by
  rcases c.orient with e|e
  · rw [e]; exact K.one_mem
  · rw [e]; exact K.neg_mem K.one_mem

theorem Defined.origin (h : c.Defined K) : Over K c.O := by
  simpa [anchor,world] using h.feet 0

theorem Defined.gaps (h : c.Defined K) : c.E ∈ K ∧ c.F ∈ K := by
  have p := K.div_mem (K.sub_mem (h.feet 1).1 h.origin.1) h.sign
  have r := K.div_mem (K.sub_mem (h.feet 2).1 h.origin.1) h.sign
  simp only [anchor,world,add_sub_cancel_left,mul_div_cancel_left₀ _ c.sign_ne] at p r
  exact ⟨p,by simpa using K.sub_mem r p⟩

theorem Defined.slope (h : c.Defined K) : c.slope ∈ K := by
  have z := K.div_mem (K.sub_mem (h.feet 2).2.1 h.origin.2.1) (K.add_mem h.gaps.1 h.gaps.2)
  simpa only [anchor,world,add_sub_cancel_left,mul_div_cancel_right₀ _
    (add_pos c.E_pos c.positive).ne'] using z

theorem Defined.offset (h : c.Defined K) : c.μ ∈ K := by
  have z := K.div_mem (K.sub_mem (h.feet 1).2.1 h.origin.2.1) h.gaps.1
  simp only [anchor,world,add_sub_cancel_left,add_div,mul_div_cancel_right₀ _ c.E_pos.ne'] at z
  simpa using K.sub_mem z h.slope

theorem Defined.ratio (h : c.Defined K) : c.h ∈ K := by
  have z := K.div_mem h.gaps.1 h.gaps.2
  simp only [E,mul_div_cancel_left₀ _ c.positive.ne'] at z
  simpa using K.sub_mem z K.one_mem

theorem Defined.plane (h : c.Defined K) : c.g.1 ∈ K ∧ c.g.2 ∈ K := by
  have p := K.div_mem (K.sub_mem (h.feet 1).2.2 h.origin.2.2) h.gaps.1
  have r := K.div_mem (K.sub_mem (h.feet 2).2.2 h.origin.2.2) (K.add_mem h.gaps.1 h.gaps.2)
  have u : c.g.1*c.sign+c.g.2*(c.slope+c.μ) ∈ K := by
    convert p using 1
    simp only [anchor,world]
    field_simp [c.E_pos.ne']
    ring
  have v : c.g.1*c.sign+c.g.2*c.slope ∈ K := by
    convert r using 1
    simp only [anchor,world]
    field_simp [(add_pos c.E_pos c.positive).ne']
    ring
  have y : c.g.2 ∈ K := by
    have z := K.div_mem (K.sub_mem u v) h.offset
    rw [show c.g.1*c.sign+c.g.2*(c.slope+c.μ)-(c.g.1*c.sign+c.g.2*c.slope) = c.g.2*c.μ by ring,
      mul_div_cancel_right₀ _ c.off] at z
    exact z
  have x := K.div_mem (K.sub_mem v (K.mul_mem y h.slope)) h.sign
  rw [add_sub_cancel_right,mul_div_cancel_right₀ _ c.sign_ne] at x
  exact ⟨x,y⟩

theorem Defined.rate (h : c.Defined K) (i : Index) : Over K (c.rate i) := by
  have a : (3000 : ℝ) ∈ K := by exact_mod_cast natCast_mem K 3000
  have v : c.vx i ∈ K := K.div_mem (K.mul_mem h.scale (K.intCast_mem _)) a
  have x := K.mul_mem h.sign v
  have y : c.vy i ∈ K :=
    K.add_mem (K.add_mem h.bias (K.mul_mem h.slope v))
      (K.div_mem (K.mul_mem (K.mul_mem h.offset h.scale)
        (K.add_mem (K.intCast_mem _) (K.mul_mem (K.intCast_mem _) h.ratio))) a)
  exact ⟨x,y,K.add_mem (K.add_mem K.one_mem (K.mul_mem h.plane.1 x)) (K.mul_mem h.plane.2 y)⟩

theorem Defined.point (h : c.Defined K) {t : ℝ} (ht : t ∈ K) (i : Index) :
    Over K (c.point t i) := by
  have a : Over K (c.foot i) := by rw [c.foot_eq]; exact h.feet _
  have v := h.rate i
  exact ⟨K.add_mem a.1 (K.mul_mem ht v.1),K.add_mem a.2.1 (K.mul_mem ht v.2.1),
    K.add_mem a.2.2 (K.mul_mem ht v.2.2)⟩

theorem Defined.tip (h : c.Defined K) {q T : ℝ} (hq : q ∈ K) (hT : T ∈ K) (j : Fin 29) :
    Over K (c.candidate q T j) := by
  have a : (200 : ℝ) ∈ K := by exact_mod_cast natCast_mem K 200
  have v : c.tipDrift q j ∈ K :=
    K.add_mem h.bias (K.div_mem (natCast_mem K j.val) (K.mul_mem a hq))
  let x := K.mul_mem h.sign K.zero_mem
  let y := K.mul_mem v hT
  exact ⟨K.add_mem h.origin.1 x,K.add_mem h.origin.2.1 y,
    K.add_mem (K.add_mem (K.add_mem h.origin.2.2 hT) (K.mul_mem h.plane.1 x)) (K.mul_mem h.plane.2 y)⟩

def Defined.choices (h : c.Defined K) {q t : ℝ} (ok : c.Valid q) (hq : q ∈ K)
    (tp : 0 < t) : Branches.TipChoice where
  O := c.O
  allowed W := c.Allowed q t W ∧ Over K W
  high m := by
    obtain ⟨n,large⟩ := exists_nat_gt (max t m)
    have hi := (le_max_left t m).trans_lt large
    obtain ⟨j,good⟩ := c.grid_avoids tp hi (by linarith only [ok.many] : 0 < q)
    exact ⟨n,(le_max_right t m).trans large.le,_,ok.tall (tp.trans hi) j,
      ⟨n,hi,j,rfl,good⟩,h.tip hq (natCast_mem K n) j⟩

end Chart

variable {K : Subfield ℝ} {M q : ℝ} {F D : Type} {walls : F → V3 → Prop}
    {rim : D → Fin 3 → V3} {rank : D → ℝ}

theorem Spacing.field (s : Spacing M q walls rim rank) (f : Frames walls rim)
    (hM : M ∈ K) (hq : q ∈ K) (hr : ∀ d, rank d ∈ K)
    (h : ∀ d i, Over K (rim d i)) :
    ∃ (σ : D → Order) (c : D → Chart),
      ∀ d, Placed M q walls (rim d) (rank d) (σ d) (c d) ∧ (c d).Defined K := by
  choose σ c hc grid using s.place_grid f
  refine ⟨σ,c,fun d => ⟨hc d,?_,?_,?_⟩⟩
  · rw [(hc d).exact]
    exact fun i => h d _
  · rwa [(hc d).scale]
  · obtain ⟨j,a⟩ := grid d
    rw [a]
    have two : (2 : ℝ) ∈ K := by exact_mod_cast natCast_mem K 2
    have sixty : (60 : ℝ) ∈ K := by exact_mod_cast natCast_mem K 60
    exact K.add_mem (K.div_mem (K.sub_mem (K.sub_mem (K.mul_mem two (hr d)) hq)
      K.one_mem) (K.mul_mem two hq)) (K.div_mem (natCast_mem K _) (K.mul_mem sixty hq))

theorem rational_fraction {x : ℝ} (h : x ∈ rationals) :
    ∃ f : Dilation.Fraction, f.real = x := by
  obtain ⟨a,rfl⟩ := RingHom.mem_fieldRange.mp h
  exact ⟨⟨a.num,a.den,a.den_pos⟩,Rat.cast_def a |>.symm⟩

theorem rational_input {A : Type} (p : A → V3) (h : ∀ x, Over rationals (p x)) :
    ∃ f : Dilation.Input A, Dilation.positions f = p := by
  choose x hx using fun i => rational_fraction (h i).1
  choose y hy using fun i => rational_fraction (h i).2.1
  choose z hz using fun i => rational_fraction (h i).2.2
  refine ⟨fun i => ![x i,y i,z i],?_⟩
  funext i
  exact Prod.ext (hx i) (Prod.ext (hy i) (hz i))

end VertexDecision.DiskSection

namespace VertexDecision.Cap.Outline
open Flare DiskSection
open scoped Classical

variable {V T P B U : Type} {r : T}
variable {L : Outline V T P} {special : P} {sel : Nonroot r → Fin 3}
variable {order : Ordinary P sel → Bool}
variable [Fintype P] [Fintype T]
variable {C : Walls.Base L.perm B U} {count : Fintype.card T + 2 = Fintype.card (Option P)}
variable {pos : CoreV V P B sel → V3}
variable {M q : ℝ} {rank : UnitDisk P sel → ℝ} {K : Subfield ℝ}

omit [Fintype P] [Fintype T] in
theorem installed_over (b : Batch (UnitDisk P sel))
    (hp : ∀ x, Over K (pos x)) (frames : ∀ d, (b.chart d).Defined K)
    (ht : ∀ d, b.t d ∈ K) (hw : ∀ d, Over K (b.W d)) :
    ∀ x, Over K (install sel pos b x) := by
  rintro ((x|⟨d,_|i⟩)|y)
  · exact hp _
  · exact hw _
  · exact (frames d).point (ht d) i
  · exact hp _

theorem CoreGeometry.extendField (core : L.CoreGeometry special sel order C count pos)
    (s : Spacing M q (L.coreFace special sel order C count pos) (rimPos sel pos) rank)
    (hM : M ∈ K) (hq : q ∈ K) (hr : ∀ d, rank d ∈ K)
    (hp : ∀ x, Over K (pos x))
    (t : UnitDisk P sel → ℝ) (tp : ∀ d, 0 < t d) (ht : ∀ d, t d ∈ K)
    (height : UnitDisk P sel → ℝ) :
    ∃ b : Batch (UnitDisk P sel), b.Valid M q (L.coreFace special sel order C count pos)
        (rimPos sel pos) rank ∧ b.t = t ∧
      (∀ d, ∃ T, height d ≤ T ∧ Branches.Tall (b.chart d).O (b.W d) T) ∧
      (∀ x, Over K (install sel pos b x)) ∧
      L.Installed special sel order C count b.sort (install sel pos b) := by
  obtain ⟨σ,c,h⟩ := s.field core.frame hM hq hr (fun _ _ => hp _)
  have choice (d) := ((h d).2.choices (h d).1.valid hq (tp d)).high (height d)
  choose H high W tall good using choice
  let b : Batch (UnitDisk P sel) := ⟨σ,c,t,W⟩
  have ok : b.Valid M q (L.coreFace special sel order C count pos) (rimPos sel pos) rank :=
    ⟨s,fun d => (h d).1,tp,fun d => (good d).1⟩
  exact ⟨b,ok,rfl,fun d => ⟨_,high d,tall d⟩,
    installed_over b hp (fun d => (h d).2) ht (fun d => (good d).2),install_correct core ok⟩

end VertexDecision.Cap.Outline
