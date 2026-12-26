import VertexDecision.UniversalContactLink

noncomputable section
namespace VertexDecision.Ten.Contact
open Flare End

variable {d δ j t s : ℝ} {S : Set V2}

open Lock Lock.Plate
open UniversalWrite (hull_heights hull_depth)
variable {h : ℝ} {p b : V2}

def fixed (d δ : ℝ) := tipAt d δ 0 (-E) (-N)
def mobile (d δ : ℝ) (p : V2) := tipAt d δ p E N

structure StrictTether (d s h : ℝ) (p b : V2) : Prop where
  upper : marked s h 0 b (path 0 b)
  lower : marked s h p b (path p b)
  link_width : belt (placed 0 b h) (3*s^2) ∧ belt (placed p b h) (3*s^2)
  split : p.2 < b.2 ∧ b.2 < 0
  up : convexHull ℝ (fixed d (s^2)) ∩ convexHull ℝ (placed 0 b h) = {0}
  bend : convexHull ℝ (placed p b h) ∩ convexHull ℝ (placed 0 b h) = {b}
  down : convexHull ℝ (mobile d (s^2) p) ∩ convexHull ℝ (placed p b h) = {p}
  ends : Disjoint (convexHull ℝ (mobile d (s^2) p)) (convexHull ℝ (fixed d (s^2)))
  crossUp : Disjoint (convexHull ℝ (mobile d (s^2) p)) (convexHull ℝ (placed 0 b h))
  crossDown : Disjoint (convexHull ℝ (placed p b h)) (convexHull ℝ (fixed d (s^2)))

theorem vertical_gap {A B : Set V2} {u v : ℝ} (l : low A u) (r : high B v) (e : u < v) :
    Disjoint (convexHull ℝ A) (convexHull ℝ B) := by
  apply Set.disjoint_left.mpr
  intro x a b
  exact (not_le.mpr e) ((hull_depth r b).trans (hull_heights l a))

theorem strict_links (a : Range d (s^2)) (pos : 0 < s) (small : |h| ≤ 1/10)
    (x : |p.1| ≤ s^2/100) (y : |p.2+2*s^2| ≤ s^2/100) :
    ∃ b, StrictTether d s h p b := by
  have d' : 0 < s^2 := pow_pos pos _
  obtain ⟨b,u,v,i,j⟩ := Slide.bend_exists d' x y
  obtain ⟨pb,neg,k,l,lo,hi,w,z⟩ := link_layout d' small x y i j
  have f := tip_peak a p
  have g := tip_trough a
  have l' : low (mobile d (s^2) p) p.2 := by
    intro q hq
    rcases f.2 q hq with rfl|e
    · exact le_rfl
    simpa [dot2,N] using e.le
  have h' : high (fixed d (s^2)) 0 := by
    intro q hq
    rcases g.2 q hq with rfl|e
    · exact le_rfl
    simpa [dot2,N] using e.le
  have m : peak N b (placed p b h) := by
    refine rod_peak d' ?_ ?_ small
    · rw [Prod.fst_sub,abs_le]
      constructor <;> linarith only [(abs_le.mp i).1,(abs_le.mp i).2,
        (abs_le.mp x).1,(abs_le.mp x).2,d']
    rw [Prod.snd_sub,abs_le]
    constructor <;> linarith only [(abs_le.mp j).1,(abs_le.mp j).2,
      (abs_le.mp y).1,(abs_le.mp y).2,d']
  refine ⟨b,path.marked _ ?_,path.marked _ ?_,⟨k,l⟩,⟨pb,neg⟩,?_,?_,?_,
    vertical_gap l' h' (pb.trans neg),vertical_gap l' hi pb,vertical_gap w h' neg⟩
  · rw [sub_zero]
    simpa only [← pow_mul] using u
  · rw [← neg_sub]
    simp [sq2,dot2,← pow_mul] at v ⊢
    linarith only [v]
  · apply one_pin g (rod_pins 0 b h).1
    intro x hx
    simpa [dot2,N] using lo x hx
  · apply one_pin m (rod_pins 0 b h).2
    intro x hx
    simpa [dot2,N] using hi x hx
  apply one_pin f (rod_pins p b h).1
  intro x hx
  simpa [dot2,N] using z x hx

end VertexDecision.Ten.Contact
