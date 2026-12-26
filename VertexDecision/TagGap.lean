import VertexDecision.TagRoom
import VertexDecision.TileNet

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare
open VertexDecision.Slide (Near)

variable {A B : Set V2} {x y p q u v a b : V2} {r t : ℝ}

def Squared (A : Set V2) (p : V2) (r : ℝ) := ∀ z ∈ A, sq2 (z-p) ≤ r

theorem Squared.hull (h : Squared A p r) : Squared (convexHull ℝ A) p r := by
  let D := {z : V2 | sq2 (z-p) ≤ r}
  have c : Convex ℝ D := by
    intro z hz w hw α β lo hi sum
    have i : sq2 (z-p) ≤ r := hz
    have j : sq2 (w-p) ≤ r := hw
    change sq2 (α • z + β • w-p) ≤ r
    have eq : sq2 (α • z + β • w-p) =
        α*sq2 (z-p) + β*sq2 (w-p) - α*β*sq2 (z-w) := by
      rw [show β = 1-α by linarith]
      simp [sq2,dot2]; ring
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left i lo,mul_le_mul_of_nonneg_left j hi,
      mul_nonneg (mul_nonneg lo hi) (Plane.sq_nonneg (z-w)),congrArg (· * r) sum]
  exact fun _ hz => convexHull_min (t := D) (fun _ w => h _ w) c hz

theorem Squared.clear (a : Squared A p r) (b : Squared B q t) (far : 2*(r+t) < sq2 (p-q)) :
    Apart A B := by
  apply (separation_iff _ _).mp
  apply Set.disjoint_left.mpr
  intro z hx hy
  have inA := a.hull z (interior_subset hx)
  have inB := b.hull z (interior_subset hy)
  have k : sq2 (p-q)+sq2 (z-p+(z-q)) = 2*(sq2 (z-p)+sq2 (z-q)) := by
    simp [sq2,dot2]; ring
  linarith only [k,far,inA,inB,Plane.sq_nonneg (z-p+(z-q))]

theorem tagRegion.separate (first : tagRegion p u v A) (second : tagRegion q a b B)
    (far : 11/10 ≤ sq2 (p-q)) : Apart A B :=
  Squared.clear (p := p) (q := q) (r := (51/100)^2) (t := (51/100)^2)
    (fun _ h => (first _ h).2.2) (fun _ h => (second _ h).2.2) (by linarith)

theorem tagRegion.off_box (first : tagRegion p u v A) (second : Within q B)
    (far : 8/5 ≤ |p.1-q.1| ∨ 8/5 ≤ |p.2-q.2|) : Apart A B := by
  have fst (z : V2) (h : z ∈ A) := first.near h
  simp only [Within,Near,abs_le,Prod.fst_sub,Prod.snd_sub] at fst second
  rcases far with hx|hy
  · rcases le_abs.mp hx with h|h
    · exact backward (WestOf.side (h := q.1+1) (fun z hz => by linarith [second _ hz])
        (fun z hz => by linarith [fst _ hz]))
    · exact WestOf.side (h := q.1-1) (fun z hz => by linarith [fst _ hz]) (fun z hz => by linarith [second _ hz])
  · rcases le_abs.mp hy with h|h
    · exact backward (low.over (d := q.2+1) (fun z hz => by linarith [second _ hz])
        (fun z hz => by linarith [fst _ hz]))
    · exact low.over (d := q.2-1) (fun z hz => by linarith [fst _ hz]) (fun z hz => by linarith [second _ hz])

end VertexDecision.Lock.Plate

namespace VertexDecision.Trace
open Flare Lock.Plate
open VertexDecision.Slide (Near)

def pivot (a b : Pt) : V2 := ((a.1:ℝ)+b.1,(a.2:ℝ)+b.2)

variable {a b c d : Pt} {p q u v x y : V2} {A B : Set V2}

theorem remote_slot (site : step a b) (left : a ≠ c) (right : b ≠ c) :
    2 ≤ |(pivot a b).1-(center c).1| ∨ 2 ≤ |(pivot a b).2-(center c).2| := by
  have e : 2 ≤ |a.1+b.1-2*c.1| ∨ 2 ≤ |a.2+b.2-2*c.2| := by
    simp only [Ne,Prod.ext_iff] at left right
    simp only [abs_eq_max_neg]
    have cells := step_split site
    omega
  simp only [pivot,center]
  exact_mod_cast e

theorem distinct_slot (first : step a b) (second : step c d)
    (diff : ¬(a = c ∧ b = d)) (rev : ¬(a = d ∧ b = c)) :
    2 ≤ |(pivot a b).1-(pivot c d).1| ∨ 2 ≤ |(pivot a b).2-(pivot c d).2| ∨
    1 ≤ |(pivot a b).1-(pivot c d).1| ∧ 1 ≤ |(pivot a b).2-(pivot c d).2| := by
  have e : 2 ≤ |a.1+b.1-(c.1+d.1)| ∨ 2 ≤ |a.2+b.2-(c.2+d.2)| ∨
      1 ≤ |a.1+b.1-(c.1+d.1)| ∧ 1 ≤ |a.2+b.2-(c.2+d.2)| := by
    simp only [Prod.ext_iff] at diff rev
    simp only [abs_eq_max_neg]
    rcases step_split first with h|h|h|h <;>
      rcases step_split second with e|e|e|e <;> omega
  simp only [pivot]
  exact_mod_cast e

private theorem loss {x y a b : ℝ} (w : |a-b| ≤ 1/5) :
    |x-y|-1/5 ≤ |(x+a)-(y+b)| := by
  have e := abs_sub_abs_le_abs_sub (x-y) ((x+a)-(y+b))
  rw [show x-y-(x+a-(y+b)) = -(a-b) by ring,abs_neg] at e
  linarith

theorem tag_tile (site : step a b) (left : a ≠ c) (right : b ≠ c)
    (near : Near (1/5) (p-q)) (tag : tagRegion (pivot a b+p) u v A)
    (tile : Within (center c+q) B) : Apart A B := by
  apply tag.off_box tile
  simp only [Near,Prod.fst_sub,Prod.snd_sub] at near
  simp only [Prod.fst_add,Prod.snd_add]
  rcases remote_slot site left right with h|h
  · exact .inl (le_trans (by linarith) (loss (x := (pivot a b).1) (y := (center c).1) near.1))
  · exact .inr (le_trans (by linarith) (loss (x := (pivot a b).2) (y := (center c).2) near.2))

theorem tag_tag (first : step a b) (second : step c d)
    (diff : ¬(a = c ∧ b = d)) (rev : ¬(a = d ∧ b = c))
    (near : Near (1/5) (p-q)) (left : tagRegion (pivot a b+p) u v A)
    (right : tagRegion (pivot c d+q) x y B) : Apart A B := by
  apply left.separate right
  let X := (pivot a b+p-(pivot c d+q)).1
  let Y := (pivot a b+p-(pivot c d+q)).2
  have lower : |(pivot a b).1-(pivot c d).1|-1/5 ≤ |X| :=
    loss near.1
  have upper : |(pivot a b).2-(pivot c d).2|-1/5 ≤ |Y| :=
    loss near.2
  change 11/10 ≤ X*X + Y*Y
  rcases distinct_slot first second diff rev with i|j|⟨i,j⟩
  · have k := (sq_le_sq₀ (show (0:ℝ) ≤ 9/5 by norm_num) (abs_nonneg X)).mpr (by linarith)
    rw [sq_abs] at k
    linarith [sq_nonneg Y]
  · have k := (sq_le_sq₀ (show (0:ℝ) ≤ 9/5 by norm_num) (abs_nonneg Y)).mpr (by linarith)
    rw [sq_abs] at k
    linarith [sq_nonneg X]
  · have k := (sq_le_sq₀ (show (0:ℝ) ≤ 4/5 by norm_num) (abs_nonneg X)).mpr (by linarith)
    have l := (sq_le_sq₀ (show (0:ℝ) ≤ 4/5 by norm_num) (abs_nonneg Y)).mpr (by linarith)
    rw [sq_abs] at k l
    linarith

end VertexDecision.Trace
