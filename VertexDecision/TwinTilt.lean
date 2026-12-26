import VertexDecision.TwinVector
import VertexDecision.TreeCost

noncomputable section
namespace VertexDecision
open Flare
open scoped Classical

namespace Tilt
variable {a b c : ℕ} {s : Seeds} {d d' : ℝ} {n p : V2}

theorem scale_twin (h : Twin s a d d') : Twin s (3*a+2) (scale d) (scale d') :=
  ((Twin.two.mul h).div ((Twin.one 0).add (h.pow 2))).mono (by omega)

theorem cosine_twin (h : Twin s a d d') : Twin s (4*a+2) (cosine d) (cosine d') :=
  (((Twin.one 0).sub (h.pow 2)).div ((Twin.one 0).add (h.pow 2))).mono (by omega)

theorem ratio_twin (h : Twin s a d d') (u : SmallRat2 b n) (v : SmallRat2 c p) :
    Twin s (2*a+6*b+2*c+3) (ratio d n p) (ratio d' n p) := by
  have u := Twin2.fixed (s:=s) u
  have v := Twin2.fixed (s:=s) v
  have m := (u.1.pow 2).add (u.2.pow 2)
  have t := (Twin.one 0).add ((h.pow 2).mul m)
  exact ((u.dot v).div t).mono (by omega)


theorem plan_twin (h : Twin s a d d') (u : SmallRat2 b n) (v : SmallRat2 c p) :
    Twin3 s (planBits a b c) (plan d n p) (plan d' n p) := by
  have w := ratio_twin h u v
  have u := Twin2.fixed (s:=s) u
  have v := Twin2.fixed (s:=s) v
  have m := Twin.two.mul (h.pow 2)
  have x := v.1.sub ((m.mul u.1).mul w)
  have y := v.2.sub ((m.mul u.2).mul w)
  have j := y.add (((Twin.one 0).sub (h.pow 2)).mul w)
  have k := ((cosine_twin h).neg.mul y).add
    ((scale_twin h).mul ((Twin.two.mul h).mul w))
  unfold planBits
  exact ⟨x.mono (by omega),j.mono (by omega),k.mono (by omega)⟩


variable {U E : Type} [Fintype E] (G : Cap.Links U E)
  {l r : E → V2} {N : U → V2} (h : Twin s a d d')
  (u : ∀ i, SmallRat2 b (N i)) (f : ∀ i, SmallRat2 c (l i)) (g : ∀ i, SmallRat2 c (r i))
  (v : SmallRat2 c p)

include h u f g v in
theorem layout_twin (i : U) :
    Twin3 s (layoutBits a b c (Fintype.card E)) (layout G l r N d i p) (layout G l r N d' i p) := by
  let jump (d : ℝ) (e : E) := if G.side e i then (0:V3) else
    plan d (N (G.left e)) (l e) - plan d (N (G.right e)) (r e)
  have step (e : E) : Twin3 s (2*planBits a b c+1) (jump d e) (jump d' e) := by
    unfold jump
    split
    · exact Twin3.zero _
    · rw [two_mul]
      exact (plan_twin h (u _) (f e)).sub (plan_twin h (u _) (g e))
  have off := Twin3.sum (f:=jump d) (g:=jump d') Finset.univ (fun e _ => step e)
  exact (plan_twin h (u _) v).add off

theorem compress_twin {q q' : V3} (h : Twin s a d d') (t : Twin3 s b q q') :
    Twin3 s (3*a+2+b) (compress d q) (compress d' q') :=
  ⟨t.1.mono (by omega),(scale_twin h).mul t.2.1,t.2.2.mono (by omega)⟩

end Tilt

namespace Cap.Pins
open Tilt
variable {U K R : Type} [Fintype K] (A : Pins U K R)
    {C : R → P2} {N : U → P2} {a b c : ℕ} {s : Seeds} {d d' : ℝ}


theorem position_twin (h : Twin s a d d') (u : ∀ i, SmallRat2 b (real2 (N i)))
    (v : ∀ i, SmallRat2 c (real2 (C i))) (x : A.Bottom) :
    Twin2 s (placeBits a b c (Fintype.card K)) (A.view C N d x) (A.view C N d' x) ∧
    Twin3 s (placeBits a b c (Fintype.card K)) (A.solid C N d x) (A.solid C N d' x) := by
  have k := layout_twin A.graph (l:=real2 ∘ A.firstAt C) (r:=real2 ∘ A.secondAt C)
    (N:=real2 ∘ N) h u (fun i => v _) (fun i => v _) (v x.val) (A.owner x.val)
  have t : layoutBits a b c (Fintype.card K) ≤ placeBits a b c (Fintype.card K) :=
    Nat.le_add_left _ _
  exact ⟨⟨k.1.mono t,k.2.1.mono t⟩,compress_twin h k⟩

end Cap.Pins
end VertexDecision
