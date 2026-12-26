import VertexDecision.UniversalSweepAxis
import VertexDecision.UniversalBraceFork
import VertexDecision.UniversalRegularFork

noncomputable section
namespace VertexDecision.Universal.Prong
open Flare Trace.Build
open Trace hiding pin
open Ten.World (Pose)
open Fabric.Tines (point shape pin outline)
open Lock.Plate (StrictSide)
open scoped Classical
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {T : Pose} {r : ℝ} {L : ℚ} {p q : Pt}

def budget (T : Pose) (r : ℝ) (x : V2) : ℝ :=
  if x = point T r 2 ∨ x = point T r 5 ∨ x = point T r 8 then 6/25 else 3/4

theorem own (T : Pose) (r : ℝ) (x : V2) :
    0 < budget T r x ∧ budget T r x ≤ 3/4 := by
  unfold budget
  split <;> norm_num

theorem occupied (T : Pose) (r : ℝ) (j : Option Bool) :
    budget T r (point T r (pin j)) = 6/25 := by
  rcases j with _|(_|_) <;> simp [pin,budget]

theorem cost (big : 40000 ≤ r) (T : Pose) (i : Fin 10) :
    Ten.Fork.limit i / 10 ≤ min (budget T r (point T r i)) (budget T r (point T r (i+1))) := by
  simp only [budget,(Fabric.Tines.injective T big).eq_iff]
  fin_cases i <;> norm_num [Ten.Fork.limit,Fin.reduceFinMk,Fin.reduceAdd,min_def]

theorem projected (T : Pose) (r : ℝ) (i : Fin 10) :
    dot2 T.v (point T r i) = (Ten.Fork.tile r i).2 / 10 := by
  have e : point T r i = embed T 0 1 ((1/10:ℝ) • Ten.Fork.tile r i) := by
    ext <;> simp [point,embed,Lock.place] <;> ring
  rw [e,Sweep.directed]
  simp [dot2]
  ring

theorem first (T : Pose) (big : 40000 ≤ r) :
    Leads T.v (point T r 2) (shape T r) := by
  rintro _ ⟨i,rfl⟩ e
  rw [projected,projected]
  exact div_lt_div_of_pos_right ((Ten.Fork.span (by linarith : 10000 ≤ r) i).1
    (by rintro rfl; contradiction)) (by norm_num)

theorem step (big : 40000 ≤ r) {i j : Fin 10}
    (e : StrictSide (shape T r) (point T r i) (point T r j)) :
    i = j ∨ i+1 = j ∨ j+1 = i := by
  by_contra! h
  have g := Fabric.Tines.injective T big
  by_cases t : 0 < Lock.det T.u T.v
  · have a := (Fabric.Tines.strict T big i j h.1 h.2.1).1 t
    rcases e _ (Set.mem_range_self (i+1)) with l|l|l
    · rw [l,sub_self] at a
      simp [Lock.det] at a
    · exact h.2.1 (g l)
    simp only [Lock.det,Prod.fst_sub,Prod.snd_sub] at a l
    linarith
  have a := (Fabric.Tines.strict T big j i h.1.symm h.2.2).2 t
  rcases e _ (Set.mem_range_self (j+1)) with l|l|l
  · exact h.2.2 (g l)
  · rw [l,sub_self] at a
    simp [Lock.det] at a
  simp only [Lock.det,Prod.fst_sub,Prod.snd_sub] at a l
  linarith

theorem fits (big : 40000 ≤ r) (v : rational2 T.v) :
    Lens.Fits (outline T r) 1 (3/4) (budget T r) T.v := by
  unfold Lens.Fits
  rw [Fabric.Tines.corners]
  refine ⟨v,T.axes.second,zero_lt_one,⟨3/4,by norm_num,Fabric.Tines.broad T r,by norm_num⟩,
    by norm_num,?_⟩
  have l (i : Fin 10) :
      |dot2 T.v (point T r i)-dot2 T.v (point T r (i+1))| <
        min (budget T r (point T r i)) (budget T r (point T r (i+1))) := by
    rw [projected,projected,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<10)]
    exact lt_of_lt_of_le (div_lt_div_of_pos_right
      (Ten.Fork.span (by linarith : 10000 ≤ r) i).2 (by norm_num)) (cost big T i)
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
  rcases step big e with rfl|rfl|rfl
  · simpa using (own T r (point T r i)).1
  · exact l i
  rw [abs_sub_comm,min_comm]
  exact l j

end VertexDecision.Universal.Prong

