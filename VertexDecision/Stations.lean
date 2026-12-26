import VertexDecision.Floorplan
import VertexDecision.Pickup

noncomputable section
namespace VertexDecision.Trace
open VertexDecision.Array Flare Slide
open Lock.Plate

def designs (s : Slot) : Rail.Plan := fun i =>
  if i = 0 then some .bottom else if i = 1 then some .top else
  if i = 2 then some .bottom else if i = 3 then some (if s.swap then .right else .top)
  else if i = 4 ∨ i = 6 then some .left else some .right

def focus (z : Slot) (i : Fin 8) : V2 :=
  center (anchor (z.bring (Rail.a i)))

def firstTip (s : ℝ) (z : Slot) := focus z 3 + s^2 • N
def middleTest (s : ℝ) (z : Slot) := focus z 1 - firstTip s z
def tangent (z : Slot) := if z.swap then N else E
def transverse (z : Slot) := if z.swap then E else N

def Mount (s : ℝ) (z : Slot) (F G : Pose) :=
  ∃ p u v b f g, Rig s ((Lock.delta s)^2) p u v b f g ∧
    Triple s p u v (middleTest s z) 800 2500 (tangent z) (transverse z) ∧
    ∀ x, G x = F (firstTip s z + move s p u v (x-firstTip s z))

theorem basis (z : Slot) : Axes (tangent z) (transverse z) := by
  cases h : z.swap
  · simpa only [tangent,transverse,h,ite_false,Bool.false_eq_true,Lock.E,Lock.N,E,N] using axes_std
  · simpa only [tangent,transverse,h,ite_true,Lock.E,Lock.N,E,N] using axes_swapped

theorem site (z : Slot) (i : Fin 8) :
    focus z i = focus z 3 + (800*((i.val:ℝ)-3)) • tangent z := by
  ext <;> cases h : z.swap <;>
    simp [focus,center,anchor,Slot.bring,Rail.a,Rail.atX,tangent,h,E,N] <;> ring

theorem positions (s : ℝ) (z : Slot) :
    middleTest s z - (800:ℝ) • tangent z = focus z 0 - firstTip s z ∧
    middleTest s z + (800:ℝ) • tangent z = focus z 2 - firstTip s z := by
  unfold middleTest
  rw [site z 1,site z 0,site z 2]
  constructor <;> ext <;> norm_num <;> ring

variable {s : ℝ} {z : Slot} {F G : Pose} {a b : V2}

theorem Mount.read (h : Mount s z F G) (pos : 0 < s) (sm : s ≤ 1/10000) :
    tether s (tangent z) (transverse z) F G := by
  obtain ⟨_,_,_,_,_,_,r,t,f⟩ := h
  exact read_tether r pos sm (basis z) t f

def Tiny (s : ℝ) := 0 < s ∧ s ≤ 1/1000000000

theorem Tiny.sm (h : Tiny s) : s ≤ 1/10000 := h.2.trans (by norm_num)

theorem nearby (h : Tiny s) (z : Slot) (i : Fin 8) (sm : i.val ≤ 2) :
    Near 2500 (focus z i - firstTip s z) := by
  unfold firstTip
  rw [site z i]
  have m : (i.val:ℝ) ≤ 2 := by exact_mod_cast sm
  have e := Nat.cast_nonneg (α := ℝ) i.val
  have r : s^2 ≤ 1 := by nlinarith [h.1,h.sm]
  have b : |(i.val:ℝ)-3| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  cases t : z.swap <;> simp [Near,tangent,t,E,N,abs_le] <;>
    repeat' apply And.intro
  all_goals linarith [sq_nonneg s,b]

theorem mount (h : Tiny s) (z : Slot) (near : Near (s^2/100) (b-a))
    (eq : dot2 (transverse z) (b-a) = 0) : Mount s z (trans a) (trans b) := by
  have x : |(foot s a b).1| ≤ s^2/100 := near.1
  have y : |(foot s a b).2 + 2*s^2| ≤ s^2/100 := by simpa [foot] using near.2
  have thin : |(Lock.delta s)^2| ≤ 1/10 := by
    obtain ⟨lo,hi,_⟩ := Lock.grade_range h.1 h.sm
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [h.sm]
  obtain ⟨r,rig,_⟩ := create_rig h.1 h.sm thin x y
  refine ⟨_,_,_,_,_,_,rig,Triple.forward h.1 h.sm (basis z) (by norm_num) ?_ ?_ ?_ ?_ ?_,?_⟩
  · linarith [h.2]
  · rw [(positions s z).1]
    exact nearby h _ _ (by decide)
  · exact nearby h z 1 (by decide)
  · rw [(positions s z).2]
    exact nearby h _ _ (by decide)
  · simpa [foot,dot2] using eq
  · intro p
    rw [show Lock.E = E from rfl,show Lock.N = N from rfl,shift_foot]
    unfold VertexDecision.Array.trans
    abel

end VertexDecision.Trace
