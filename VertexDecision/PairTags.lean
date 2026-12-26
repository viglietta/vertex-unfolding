import VertexDecision.Couple

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Near)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot} {i j : ℕ}
    {a : Fin 8} {t : Test} {b : Bool}


variable {u v p q : Main Q} {w r f g : Pole} {c d : Bool}

namespace Design
variable (D : Design Q s)

theorem five (h : Couple Q s u v w r) (i : (describe Q (s^4) u).owns w = true)
    (j : (describe Q (s^4) v).owns r = false) :
    disjointFive (D.region u) (D.region v) (D.screen u w false) (D.screen v r false)
      (D.screen u w true) := by
  have a := reframe (describe_ok Q D.scale u) h.holds s
  have b := reframe (describe_ok Q D.scale v) h.second s
  rw [i] at a
  rw [j] at b
  obtain ⟨a,okA,eA⟩ := a
  obtain ⟨b,okB,eB⟩ := b
  have x : disjointFive (face s a) (Lock.opposite (face s b)) (smallTag s)
      (Lock.opposite (smallTag s)) (largeTag s) :=
    Lock.aligned D.tiny.1 D.tiny.sm (supported D.tiny.1 D.tiny.sm okA)
      (supported D.tiny.1 D.tiny.sm okB)
  rw [D.location h.standing w,D.location h.other r,←eA,←eB]
  have small (u : Main Q) (w : Pole) :
      D.screen u w false = D.localMap u w '' smallTag s := by
    rw [screen,tagPose,Set.image_comp]
    rfl
  have large : D.screen u w true = D.localMap u w '' largeTag s := by
    rw [screen,tagPose,Set.image_comp]
    rfl
  rw [small,small,large,D.other_map h,physical_neg,physical_neg]
  obtain ⟨a,b,c,d,e,f,g,k,l,m⟩ := x
  have Z {A B : Set V2} (z : Apart A B) : Apart (D.localMap u w '' A) (D.localMap u w '' B) :=
    physical_apart (Post.axes _) z
  exact ⟨Z a,Z b,Z c,Z d,Z e,Z f,Z g,Z k,Z l,Z m⟩

theorem beside (h : Couple Q s u v w r) (a : Usable Q s u w c) :
    Apart (D.screen u w c) (D.region u) ∧ Apart (D.screen u w c) (D.region v) := by
  cases i : (describe Q (s^4) u).owns w
  · have j : (describe Q (s^4) v).owns r = true := by
      have t := h.alt; rw [i] at t; exact Bool.eq_true_of_not_eq_false (Ne.symm t)
    obtain ⟨_,_,u,_,_,v,_⟩ := D.five h.rev j i
    rw [a.short i]
    exact ⟨backward u,v⟩
  · have j : (describe Q (s^4) v).owns r = false := by
      have t := h.alt; rw [i] at t; exact Bool.eq_false_iff.mpr (Ne.symm t)
    obtain ⟨_,x,_,y,z,_,k,_⟩ := D.five h i j
    cases c
    · exact ⟨backward x,z⟩
    · exact ⟨backward y,k⟩

theorem attached_both (h : Couple Q s u v w r) (a : Usable Q s u w c)
    (l : Usable Q s u w d) (ne : c ≠ d) : Apart (D.screen u w c) (D.screen u w d) := by
  cases i : (describe Q (s^4) u).owns w
  · exact (ne ((a.short i).trans (l.short i).symm)).elim
  · have j : (describe Q (s^4) v).owns r = false := by
      have t := h.alt; rw [i] at t; exact Bool.eq_false_iff.mpr (Ne.symm t)
    obtain ⟨_,_,_,_,_,_,_,_,k,_⟩ := D.five h i j
    cases c <;> cases d <;> first | contradiction | exact k | exact backward k

theorem opposed (h : Couple Q s u v w r) (a : Usable Q s u w c)
    (l : Usable Q s v r d) : Apart (D.screen u w c) (D.screen v r d) := by
  cases i : (describe Q (s^4) u).owns w
  · have j : (describe Q (s^4) v).owns r = true := by
      have t := h.alt; rw [i] at t; exact Bool.eq_true_of_not_eq_false (Ne.symm t)
    obtain ⟨_,_,_,_,_,_,_,x,_,y⟩ := D.five h.rev j i
    rw [a.short i]
    cases d <;> first | exact backward x | exact backward y
  · have j : (describe Q (s^4) v).owns r = false := by
      have t := h.alt; rw [i] at t; exact Bool.eq_false_iff.mpr (Ne.symm t)
    obtain ⟨_,_,_,_,_,_,_,x,_,y⟩ := D.five h i j
    rw [l.short j]
    cases c <;> first | exact x | exact y

end Design
end VertexDecision.Trace.Build
