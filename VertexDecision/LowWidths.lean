import VertexDecision.LowChoice

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Plane Filter _root_.Topology Plates

variable {U K R : Type} (A : Pins U K R)

def adjacent (v : Belt R) (u : U) :=
  A.plates.uses u (A.plates.ground v) ∨ A.plates.uses u (A.plates.ground (A.plates.march v))

def slack (X : A.Bottom → V2) (w : U → ℝ) (ε : ℝ) := ∀ v u, A.adjacent v u →
  |(X (A.plates.ground v)).1 - (X (A.plates.ground (A.plates.march v))).1| + 8*ε < w u

variable {A} {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3} {δ : ℝ → ℝ} {w : U → ℝ}
variable (g : A.UprightFamily X pos δ w)

namespace UprightFamily
include g

theorem across (v : Belt R) (u : U) (h : A.adjacent v u) :
    |(X 0 (A.plates.ground v)).1 - (X 0 (A.plates.ground (A.plates.march v))).1| < w u := by
  by_cases s : Walls.side A.plates.march A.plates.ground v
  · obtain ⟨x,i⟩ := v
    have h0 : i = 0 := (A.plates.phase _).mp s
    subst i
    exact g.gap x u h
  · have e : A.plates.ground v = A.plates.ground (A.plates.march v) := not_not.mp s
    rw [e,sub_self,abs_zero]
    obtain ⟨_,k⟩ := g.valid.exists
    exact (k.width u).1

theorem margin [Fintype U] [Fintype R] :
    ∀ᶠ ε : ℝ in 𝓝 0, A.slack (X 0) w ε := by
  refine eventually_all.mpr fun v => eventually_all.mpr fun u => ?_
  by_cases h : A.adjacent v u
  · have k := g.across v u h
    let d := |(X 0 (A.plates.ground v)).1 - (X 0 (A.plates.ground (A.plates.march v))).1|
    have c : Continuous (fun e : ℝ => d + 8*e) := by fun_prop
    exact (c.continuousAt.eventually (gt_mem_nhds
      (show d + 8 * 0 < w u by simpa using k))).mono (fun _ m _ => m)
  · exact Eventually.of_forall fun _ e => (h e).elim

end UprightFamily

variable {x : A.Bottom → V2} {Y : Belt R → V2} {ε : ℝ}

theorem Neat.close (h : A.Neat x Y ε) (p : 0 < ε) (v : Belt R) :
    |(Y v).1 - (x (A.plates.ground v)).1| < ε := by
  have k := h.near v
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at k
  apply abs_lt.mpr
  constructor <;> nlinarith [sq_nonneg ((Y v).2 - (x (A.plates.ground v)).2)]

theorem Neat.width (h : A.Neat x Y ε) (p : 0 < ε) (s : A.slack x w ε)
    {v : Belt R} {u : U} (a : A.adjacent v u) :
    |(Y v).1 - (Y (A.plates.march v)).1| + 6*ε < w u := by
  have k := h.close p v
  have m := h.close p (A.plates.march v)
  have d := s _ _ a
  have t := abs_sub_le (Y v).1 (x (A.plates.ground v)).1 (Y (A.plates.march v)).1
  have r := abs_sub_le (x (A.plates.ground v)).1
    (x (A.plates.ground (A.plates.march v))).1 (Y (A.plates.march v)).1
  rw [abs_sub_comm] at m
  linarith

def realize (d H : ℝ) (a : V2) : V3 := (a.1,d*a.2,H)

theorem Neat.metric [Fintype U] [Fintype R] {I : Type} {L : Filter I}
    {D H : I → ℝ} {Z : I → Belt R → V2} {H₀ : ℝ}
    (h : A.Neat x Y ε) (p : 0 < ε) (s : A.slack x w ε)
    (cd : Tendsto D L (𝓝 0)) (ch : Tendsto H L (𝓝 H₀))
    (cy : ∀ v, Tendsto (fun i => Z i v) L (𝓝 (Y v))) :
    ∀ᶠ i in L, ∀ v u, A.adjacent v u →
      sq3 (realize (D i) (H i) (Z i v) - realize (D i) (H i) (Z i (A.plates.march v))) <
      (w u-6*ε)^2 := by
  refine eventually_all.mpr fun v => eventually_all.mpr fun u => ?_
  by_cases a : A.adjacent v u
  · have lim (j : Belt R) : Tendsto (fun i => realize (D i) (H i) (Z i j)) L
        (𝓝 (realize 0 H₀ (Y j))) :=
      (cy j).fst_nhds.prodMk_nhds ((cd.mul (cy j).snd_nhds).prodMk_nhds ch)
    have e := (lim v).sub (lim (A.plates.march v))
    have t := ((e.fst_nhds.mul e.fst_nhds).add
      (e.snd_nhds.fst_nhds.mul e.snd_nhds.fst_nhds)).add
      (e.snd_nhds.snd_nhds.mul e.snd_nhds.snd_nhds)
    have k : sq3 (realize 0 H₀ (Y v) - realize 0 H₀ (Y (A.plates.march v))) < (w u-6*ε)^2 := by
      have q := h.width p s a
      have l : |(Y v).1 - (Y (A.plates.march v)).1| < w u - 6*ε := by linarith
      simpa [realize,sq3,dot3,sq,abs_mul_abs_self] using
        (pow_lt_pow_left₀ l (abs_nonneg _) (by decide : (2:ℕ) ≠ 0))
    exact (t.eventually (gt_mem_nhds k)).mono (fun _ e _ => e)
  · exact Eventually.of_forall fun _ e => (a e).elim

end VertexDecision.Cap.Pins
