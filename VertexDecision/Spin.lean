import VertexDecision.PlatePlane

noncomputable section
namespace VertexDecision.Tilt
open Flare Filter _root_.Topology

def spin {F : Type} [Field F] (t : F) (p : F × F) :=
  (cosine t*p.1-scale t*p.2,scale t*p.1+cosine t*p.2)

@[simp] theorem spin_zero (p : V2) : spin 0 p = p := by simp [spin,cosine,scale]

@[simp] theorem spin_cast (t : ℚ) (p : P2) : real2 (spin t p) = spin (t:ℝ) (real2 p) := by
  simp [spin,real2,scale,cosine]

theorem spin_cont (p : V2) : Continuous (fun t => spin t p) := by
  unfold spin scale cosine
  fun_prop (disch := intro d; positivity)

theorem spin_norm (t : ℝ) (p : V2) : sq2 (spin t p) = sq2 p := by
  have h := turn t p.1 p.2
  simp only [sq2,dot2,spin]
  linear_combination h

theorem spin_isometry (t : ℝ) (p q : V2) : sq2 (spin t p - spin t q) = sq2 (p-q) := by
  rw [show spin t p - spin t q = spin t (p-q) by ext <;> simp [spin] <;> ring,spin_norm]

theorem spin_dot (t : ℝ) (v p q : V2) :
    dot2 (spin (-t) v) (p-q) = dot2 v (spin t p - spin t q) := by
  have c : cosine (-t) = cosine t := by simp [cosine]
  have s : scale (-t) = -scale t := by simp [scale,neg_div]
  simp only [dot2,spin,c,s,Prod.fst_sub,Prod.snd_sub]
  ring

theorem spin_general {p q : V2} (ne : p ≠ q) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → (spin t p).1 ≠ (spin t q).1 := by
  by_cases e : p.1 = q.1
  · have a : p.2 ≠ q.2 := fun h => ne (Prod.ext e h)
    refine Eventually.of_forall fun t ht f => a (mul_left_cancel₀ (pos ht).ne' ?_)
    simp only [spin,e,sub_right_inj] at f
    exact f
  · have g := ((spin_cont p).fst.sub (spin_cont q).fst).continuousAt (x := 0)
    have k := g.eventually_ne (by simpa using sub_ne_zero.mpr e :
      (spin 0 p).1 - (spin 0 q).1 ≠ 0)
    exact k.mono fun _ hk _ => sub_ne_zero.mp hk

end VertexDecision.Tilt
