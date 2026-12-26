import VertexDecision.DiskStrictClear

noncomputable section
namespace VertexDecision.DiskStrict
open Flare DiskArms DiskSection

def Envelope (p x : V3) (r : ℝ) : Prop :=
  |x.1-p.1| ≤ 6*r ∧ |x.2.1-p.2.1| ≤ 1000*r ∧ |x.2.2-p.2.2| ≤ 1125*r

theorem Envelope.distance {p x y : V3} {r : ℝ} (a : Envelope p x r) (b : Envelope p y r) :
    sq3 (x-y) ≤ (3100*r)^2 := by
  have diff {u v w l : ℝ} (h : |u-w| ≤ l) (k : |v-w| ≤ l) : (u-v)^2 ≤ (2*l)^2 := by
    have e : |u-v| ≤ 2*l := by linarith only [h,k,abs_sub_le u w v,abs_sub_comm w v]
    have t := pow_le_pow_left₀ (abs_nonneg _) e 2
    rwa [sq_abs] at t
  simp only [sq3,dot3,Prod.fst_sub,Prod.snd_sub]
  linarith only [diff a.1 b.1,diff a.2.1 b.2.1,diff a.2.2 b.2.2,sq_nonneg r]

theorem Envelope.tip {c : DiskSection.Chart} {q r : ℝ} (ok : c.Valid q) (pos : 0 < r)
    (j : Fin 29) : Envelope c.O (c.candidate q (1000*r) j) r := by
  have vel := ok.tip_rate j
  have u := abs_le.mp vel.rise
  have a : |(velocity c.g 0 (c.tipDrift q j)).2.2| ≤ 9/8 :=
    abs_le.mpr ⟨by linarith only [u],by linarith only [u]⟩
  rw [Chart.candidate_ray]
  simp only [Envelope,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    add_sub_cancel_left,abs_mul,abs_of_pos (show 0 < 1000*r by positivity)]
  refine ⟨?_,?_,?_⟩
  · simp [velocity]; linarith
  · linarith only [mul_le_mul_of_nonneg_left vel.cross pos.le]
  linarith only [mul_le_mul_of_nonneg_left a pos.le]

end VertexDecision.DiskStrict

namespace VertexDecision.DiskSection.Batch.Valid
open Flare DiskStrict DiskArms

variable {F D : Type} {M q B : ℝ} {walls : F → V3 → Prop}
    {rim : D → Fin 3 → V3} {rank : D → ℝ} {b : Batch D}

theorem envelope (valid : b.Valid M q walls rim rank) (frame : Frames walls rim)
    (bp : 0 < B) (small : ∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ B^2)
    (d : D) (far : 2*M*B ≤ b.t d)
    (tip : ∃ j : Fin 29, b.W d = (b.chart d).candidate q (1000*M*b.t d) j)
    (f : DiskMap.Panel) (x : V3) (hx : b.panel d f x) :
    Envelope (b.chart d).O x (M*b.t d) := by
  have u := valid.ready d
  have g := valid.positive d
  have big := valid.space.big
  have mp : 0 < M := by linarith only [big]
  have z := mul_pos mp g
  have h (k) : Nearby (b.t d) ((b.chart d).foot k) (b.chart d).O := by
    have eq : rim d (b.sort d 0) = (b.chart d).O := by
      change (rim d ∘ b.sort d) 0 = _
      rw [← u.exact]
      simp [Chart.anchor,Chart.world]
    rw [← eq]
    exact valid.broad frame bp small far k (b.sort d 0)
  have low (k) : Envelope (b.chart d).O ((b.chart d).foot k) (M*b.t d) := by
    have t := mul_le_mul_of_nonneg_right big g.le
    exact ⟨by linarith only [t,(h k).x,g],by linarith only [t,(h k).y,g],
      by linarith only [t,(h k).z,g]⟩
  have band (k) : Envelope (b.chart d).O ((b.chart d).point (b.t d) k) (M*b.t d) := by
    have e : Ray M (b.t d) (b.chart d).O (b.low d k) :=
      ⟨_,_,h k,by rw [← u.scale]; exact u.valid.speed k,rfl⟩
    obtain ⟨l,m,n⟩ := ray_size e big g
    change Envelope _ (b.low d k) _
    exact ⟨by linarith only [l],by linarith only [m,z],by linarith only [n,z]⟩
  simp only [Batch.panel,Chart.panel,Chart.face] at hx
  split at hx
  · rcases hx with rfl|rfl|rfl
    · exact band _
    · exact band _
    obtain ⟨j,hj⟩ := tip
    rw [hj,mul_assoc]
    exact Envelope.tip u.valid z j
  rcases hx with rfl|rfl|rfl|rfl
  · exact low _
  · exact low _
  · exact band _
  exact band _

end VertexDecision.DiskSection.Batch.Valid
