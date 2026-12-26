import VertexDecision.UniversalContactCore
import VertexDecision.UniversalGuide

noncomputable section
namespace VertexDecision.Ten.Contact
open Flare End

variable {d δ j t s : ℝ} {S : Set V2}

open Universal Lock

variable {F : Type} {D : Board F} {u v p q : V2} {a b i k l r : F} {w t' : ℝ}

def Keeps (D : Board F) (w : ℝ) (i : F) (xs : List V2) :=
  ∀ x ∈ xs, D.mark w i x

theorem compare_on (e : D.joined i a) (ax : Slide.Axes u v)
    (h : Keeps D w i (compareCore j t p u v)) :
    On D w a i (p-(1/10:ℝ) • (u+j • v)) (p+(1/10:ℝ) • (u+j • v)) (p-(2:ℝ) • v) := by
  refine ⟨e,h _ (by simp [compareCore]),h _ (by simp [compareCore]),h _ (by simp [compareCore]),?_⟩
  convert mul_ne_zero (by norm_num : (-2/5:ℝ) ≠ 0) (Lock.Plate.gram_det ax) using 1
  simp [Plane.det]
  ring

theorem probe (e : D.joined i a) (f : D.joined k b) (ne : i ≠ k) (ax : Slide.Axes u v)
    (h : Keeps D w i (compareCore j t p u v)) (g : Keeps D w k (compareCore j t' q (-u) (-v))) :
    Probe D w a b p q (u+j • v) v := by
  have m := compare_on f (Lock.Plate.axes_neg ax) g
  rw [smul_neg (2:ℝ),sub_neg_eq_add] at m
  refine ⟨i,k,_,_,ne,compare_on e ax h,m,?_⟩
  ext <;> simp <;> ring

theorem rise (pos : 0 < s) (e : D.joined i a) (f : D.joined k b) (ne : i ≠ k)
    (h : Keeps D w i (tipCore s p (-E) (-N)))
    (g : Keeps D w k (tipCore s (second p s) E N)) :
    riseTip D w s a b p := by
  have one : p + ((1/2,s/2):V2) = p + (1/2:ℝ) • (-(-E)-s • (-N)) := by
    ext <;> simp [E,N]; ring
  have two : p + ((-1/2,s/2):V2) = p + (1/2:ℝ) • (-E-s • (-N)) := by
    ext <;> simp [E,N] <;> ring
  have three : ((1/2,-s/2):V2) = (1/2:ℝ) • (E-s • N) := by ext <;> simp [E,N]; ring
  have four : ((-1/2,-s/2):V2) = (1/2:ℝ) • (-E-s • N) := by ext <;> simp [E,N] <;> ring
  refine ⟨i,k,ne,⟨e,h _ (by simp [tipCore]),h _ (by rw [one]; simp [tipCore]),
    h _ (by rw [two]; simp [tipCore]),?_⟩,⟨f,g _ (by simp [tipCore]),
    g _ (by rw [three]; simp [tipCore]),g _ (by rw [four]; simp [tipCore]),?_⟩⟩
  all_goals simp [Plane.det]; linarith only [pos]

theorem bend (e : D.joined i a) (f : D.joined k b)
    (u : D.pinAt w i l p 0)
    (v : D.pinAt w l r (lengthVec s) 0)
    (z : D.pinAt w r k (lengthVec s) (second p s)) :
    elbow D w s a b p := by
  refine ⟨i,k,l,r,_,_,_,_,e,f,u,v,z,?_,?_⟩
  · rw [sub_zero,length_vec]
  rw [sub_zero,length_vec]

end VertexDecision.Ten.Contact
