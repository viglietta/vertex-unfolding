import VertexDecision.RationalTilt
import VertexDecision.LowFrame

noncomputable section
namespace VertexDecision.Tilt
open Flare Flare.Sections

def embed (d : ℝ) (n p : V2) := compress d (plan d n p)

variable {d : ℝ} {n p q : V2}

theorem combine (d : ℝ) (n p q : V2) (s t : ℝ) :
    embed d n (s • p + t • q) = s • embed d n p + t • embed d n q := by
  have e : ratio d n (s • p + t • q) = s*ratio d n p + t*ratio d n q := by
    simp [ratio]
    ring
  simp only [embed,compress,plan,e]
  ext <;> simp <;> ring

theorem dot (d : ℝ) (n p q : V2) :
    dot3 (embed d n p) (embed d n q) = dot2 p q := by
  have e : embed d n p - embed d n q = embed d n (p-q) := by
    unfold embed
    rw [sub,difference]
  have a (x y : V3) : 2*dot3 x y = sq3 x+sq3 y-sq3 (x-y) := by
    simp [sq3,dot3]
    ring
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [a,e]
  unfold embed
  rw [rigid,rigid,rigid]
  simp [sq2,dot2]
  ring

def perp3 (x y : V3) : V3 :=
  (x.2.1*y.2.2-x.2.2*y.2.1,x.2.2*y.1-x.1*y.2.2,x.1*y.2.1-x.2.1*y.1)

theorem norm_perp (x y : V3) :
    sq3 (perp3 x y) = sq3 x*sq3 y-dot3 x y^2 := by
  simp [perp3,sq3,dot3]
  ring

theorem flat {S : Set V3} {o : V3} (h : ∀ x ∈ S, ∃ p, x-o = embed d n p) :
    Separation.FlatFace S := by
  let u := embed d n (1,0)
  let v := embed d n (0,1)
  let w := perp3 u v
  have unit : sq3 w = 1 := by
    rw [show w = _ from (rfl : w = perp3 u v),norm_perp]
    have a : sq3 u = 1 := by change dot3 (embed _ _ _) (embed _ _ _) = _; rw [dot]; norm_num [dot2]
    have b : sq3 v = 1 := by change dot3 (embed _ _ _) (embed _ _ _) = _; rw [dot]; norm_num [dot2]
    have c : dot3 u v = 0 := by unfold u v; rw [dot]; norm_num [dot2]
    norm_num [a,b,c]
  let l : Form := ⟨w.1,w.2.1,w.2.2,-dot3 w o⟩
  have eq (x : V3) : l.atPt x = dot3 w (x-o) := by
    simp [l,Form.atPt,dot3]
    ring
  refine ⟨l,?_,o+w,?_⟩
  · intro x a
    obtain ⟨p,r⟩ := h x a
    have e : embed d n p = p.1 • u + p.2 • v := by
      rw [← combine]
      simp
    rw [eq,r,e]
    change dot3 (perp3 u v) _ = _
    simp [perp3,dot3]
    ring
  · rw [eq,add_sub_cancel_left]
    exact (show dot3 w w = 1 from unit).trans_ne one_ne_zero

theorem lift_width {S : V3 → Prop} {X : Set V2} (f : V2 → V3)
    (image : ∀ x ∈ X, S (f x))
    (rig : ∀ x y, f x - f y = embed d n (x-y)) {w : ℝ}
    (wd : ExceedsWidth X w)
    {p a b : V2} (hp : p ∈ X) (ha : a ∈ X) (hb : b ∈ X)
    (good : Plane.det (a-p) (b-p) ≠ 0) :
    Width3 S w := by
  refine ⟨f p,f a,f b,image _ hp,image _ ha,image _ hb,?_,?_⟩
  · have gram (x y : V2) :
        dot2 x y^2 + Plane.det x y^2 = dot2 x x * dot2 y y := by
      unfold dot2 Plane.det
      ring
    rw [rig,rig,dot,sq3,sq3,dot,dot,← gram]
    exact lt_add_of_pos_right _ (sq_pos_of_ne_zero good)
  · intro s t h
    rw [rig,rig,← combine,sq3,dot] at h
    obtain ⟨x,u,y,v,l⟩ := wd _ h
    refine ⟨f x,f y,image x u,image y v,?_⟩
    rwa [rig,rig,rig,← combine,dot]

end VertexDecision.Tilt
