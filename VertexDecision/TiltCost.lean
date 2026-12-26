import VertexDecision.BandCost
import VertexDecision.Travel

noncomputable section
namespace VertexDecision
open Flare
open scoped Classical

namespace Tilt
variable {a b c : ℕ} {d : ℝ} {n p : V2}

theorem scale_cost (h : SmallRat a d) : SmallRat (3*a+2) (scale d) :=
  ((SmallRat.two.mul h).div ((SmallRat.one 0).add (h.pow 2))).mono (by omega)

theorem cosine_cost (h : SmallRat a d) : SmallRat (4*a+2) (cosine d) :=
  (((SmallRat.one 0).sub (h.pow 2)).div ((SmallRat.one 0).add (h.pow 2))).mono (by omega)

theorem ratio_cost (h : SmallRat a d) (u : SmallRat2 b n) (v : SmallRat2 c p) :
    SmallRat (2*a+6*b+2*c+3) (ratio d n p) := by
  have m := (u.1.pow 2).add (u.2.pow 2)
  have t := (SmallRat.one 0).add ((h.pow 2).mul m)
  exact ((u.dot v).div t).mono (by omega)

def planBits (a b c : ℕ) := 32*(a+b+c+1)

theorem plan_cost (h : SmallRat a d) (u : SmallRat2 b n) (v : SmallRat2 c p) :
    SmallRat3 (planBits a b c) (plan d n p) := by
  have w := ratio_cost h u v
  have m := SmallRat.two.mul (h.pow 2)
  have x := v.1.sub ((m.mul u.1).mul w)
  have y := v.2.sub ((m.mul u.2).mul w)
  have j := y.add (((SmallRat.one 0).sub (h.pow 2)).mul w)
  have k := ((cosine_cost h).neg.mul y).add
    ((scale_cost h).mul ((SmallRat.two.mul h).mul w))
  unfold planBits
  exact ⟨x.mono (by omega),j.mono (by omega),k.mono (by omega)⟩

def layoutBits (a b c e : ℕ) := planBits a b c + (2*planBits a b c+2)*e+1

variable {U E : Type} [Fintype E] (G : Cap.Links U E)
  {l r : E → V2} {N : U → V2} (h : SmallRat a d)
  (u : ∀ i, SmallRat2 b (N i)) (f : ∀ i, SmallRat2 c (l i)) (g : ∀ i, SmallRat2 c (r i))
  (v : SmallRat2 c p)

include h u f g v in
theorem layout_cost (i : U) :
    SmallRat3 (layoutBits a b c (Fintype.card E)) (layout G l r N d i p) := by
  let jump (e : E) := if G.side e i then (0:V3) else
    plan d (N (G.left e)) (l e) - plan d (N (G.right e)) (r e)
  have step (e : E) : SmallRat3 (2*planBits a b c+1) (jump e) := by
    unfold jump
    split
    · exact SmallRat3.zero _
    · rw [two_mul]
      exact (plan_cost h (u _) (f e)).sub (plan_cost h (u _) (g e))
  have off := SmallRat3.sum (f:=jump) Finset.univ (fun e _ => step e)
  exact (plan_cost h (u _) v).add off

theorem compress_cost {q : V3} (h : SmallRat a d) (t : SmallRat3 b q) :
    SmallRat3 (3*a+2+b) (compress d q) :=
  ⟨t.1.mono (by omega),(scale_cost h).mul t.2.1,t.2.2.mono (by omega)⟩

end Tilt

namespace Cap.Pins
open Tilt
variable {U K R : Type} [Fintype K] (A : Pins U K R)
    {C : R → P2} {N : U → P2} {a b c : ℕ} {d : ℝ}

def placeBits (a b c e : ℕ) := 3*a+2+layoutBits a b c e

theorem position_cost (h : SmallRat a d) (u : ∀ i, SmallRat2 b (real2 (N i)))
    (v : ∀ i, SmallRat2 c (real2 (C i))) (x : A.Bottom) :
    SmallRat2 (placeBits a b c (Fintype.card K)) (A.view C N d x) ∧
    SmallRat3 (placeBits a b c (Fintype.card K)) (A.solid C N d x) := by
  have k := layout_cost A.graph (l:=real2 ∘ A.firstAt C) (r:=real2 ∘ A.secondAt C)
    (N:=real2 ∘ N) h u (fun i => v _) (fun i => v _) (v x.val) (A.owner x.val)
  have t : layoutBits a b c (Fintype.card K) ≤ placeBits a b c (Fintype.card K) :=
    Nat.le_add_left _ _
  exact ⟨⟨k.1.mono t,k.2.1.mono t⟩,compress_cost h k⟩

def radiusBits (c r u : ℕ) := u + ((4*(c+c+1)+2)*r + 1)*r + 2

omit [Fintype K] in
theorem radius_cost [Fintype R] [Fintype U] {p : R → V2}
    (v : ∀ i, SmallRat2 c (p i)) :
    SmallRat (radiusBits c (Fintype.card R) (Fintype.card U)) (A.radius p) := by
  have row (x : R) := SmallRat.sum (f:=fun y => sq2 (p x-p y)) Finset.univ
    (fun y _ => ((v x).sub (v y)).sq)
  have table := SmallRat.sum (f:=fun x => ∑ y, sq2 (p x-p y)) Finset.univ
    (fun x _ => row x)
  have q := (SmallRat.one 0).add ((SmallRat.count (Fintype.card U)).mul
    ((SmallRat.one 0).add table))
  exact q.mono (by simp [radiusBits,add_assoc])

end Cap.Pins
end VertexDecision
