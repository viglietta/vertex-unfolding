import VertexDecision.LinkPlate
import VertexDecision.Zone

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare
open VertexDecision.Slide (Near)
open Label

abbrev Arm := Fin 7

def xArm (i : Arm) := min i.val 4
def yArm (i : Arm) := min (6-i.val) 2

def southArm : Arm → Label
  | 0 | 6 => .single
  | 5 => double
  | _ => plain

def eastArm : Arm → Label
  | 1 | 3 => double
  | 2 | 4 => .single
  | _ => plain

def northArm : Arm → Label
  | 0 | 4 => .single
  | 5 => double
  | _ => plain

def westArm : Arm → Label
  | 1 | 3 => double
  | 0 | 2 => .single
  | _ => plain

theorem arm_allowed (i : Arm) :
    Allowed (southArm i) (eastArm i) (northArm i) (westArm i) := by
  fin_cases i <;> unfold Allowed <;> decide

theorem arm_joints (i : Fin 6) :
    let a := i.castSucc
    let b := i.succ
    (xArm b = xArm a + 1 ∧ yArm b = yArm a ∧
      (westArm a).bond = true ∧ (eastArm b).bond = true ∧ (westArm a).owns ≠ (eastArm b).owns) ∨
    (xArm b = xArm a ∧ yArm b + 1 = yArm a ∧
      (northArm a).bond = true ∧ (southArm b).bond = true ∧ (northArm a).owns ≠ (southArm b).owns) := by
  fin_cases i <;> decide

def anchorArm (s : ℝ) (p u v : V2) (i : Arm) :=
  p - (2*(xArm i:ℝ)) • u + (s^2 - 2*(yArm i:ℝ)) • v

def arm (s : ℝ) (p u v : V2) (i : Arm) :=
  tile s (anchorArm s p u v i) u v (southArm i) (eastArm i) (northArm i) (westArm i)

def topArm (s : ℝ) := arm s 0 (-E) (-N)
def botArm (s : ℝ) (p : V2) := arm s p E N

variable {s h : ℝ} {p a b q u v : V2} {A B : Set V2} {i j : Arm}

theorem top_end (s : ℝ) : topArm s 6 = upperKey s := by
  have eq : anchorArm s 0 (-E) (-N) 6 = (8,-s^2) := by
    apply Prod.ext <;> norm_num [anchorArm,xArm,yArm,E,N]
  rw [topArm,arm,eq]
  rfl

theorem bot_end (s : ℝ) (p u v : V2) : arm s p u v 6 = lowerKey s p u v := by
  have eq : anchorArm s p u v 6 = p - (8:ℝ) • u + s^2 • v := by
    norm_num [anchorArm,xArm,yArm]
  rw [arm,eq]
  rfl

def EastOf (A : Set V2) (d : ℝ) := ∀ z ∈ A, d ≤ z.1
def WestOf (A : Set V2) (d : ℝ) := ∀ z ∈ A, z.1 ≤ d

theorem WestOf.side (a : WestOf A h) (b : EastOf B h) : Apart A B :=
  .inr (.inr ⟨E,h,by simp [E],fun z hz => by simpa [dot2,E] using a z hz,
    fun z hz => by simpa [dot2,E] using b z hz⟩)

theorem backward (h : Apart A B) : Apart B A :=
  (separation_iff _ _).mp ((separation_iff _ _).mpr h).symm

def Within (a : V2) (A : Set V2) := ∀ z ∈ A, Near 1 (z-a)

theorem Within.gap (x : Within a A) (y : Within b B)
    (far : a.1+2 ≤ b.1 ∨ b.1+2 ≤ a.1 ∨ a.2+2 ≤ b.2 ∨ b.2+2 ≤ a.2) : Apart A B := by
  simp only [Within,Near,Prod.fst_sub,Prod.snd_sub,abs_le] at x y
  rcases far with k|k|k|k
  · exact WestOf.side (h := a.1+1) (fun z hz => by linarith [x z hz]) (fun z hz => by linarith [y z hz])
  · exact backward (WestOf.side (h := b.1+1) (fun z hz => by linarith [y z hz]) (fun z hz => by linarith [x z hz]))
  · exact low.over (d := a.2+1) (fun z hz => by linarith [x z hz]) (fun z hz => by linarith [y z hz])
  · exact backward (low.over (d := b.2+1) (fun z hz => by linarith [y z hz]) (fun z hz => by linarith [x z hz]))

theorem top_box (pos : 0 < s) (sm : s ≤ 1/10000) (i : Arm) :
    Within (2*(xArm i:ℝ),2*(yArm i:ℝ)-s^2) (topArm s i) := by
  intro z hz
  have h := (tile_square_neg pos sm hz).near
  rw [show anchorArm s 0 (-E) (-N) i = (2*(xArm i:ℝ),2*(yArm i:ℝ)-s^2) by
    apply Prod.ext <;> simp [anchorArm,E,N]] at h
  simpa only [Near,Prod.fst_sub,Prod.snd_sub,abs_sub_comm] using h

theorem bot_box (pos : 0 < s) (sm : s ≤ 1/10000) (p : V2) (i : Arm) :
    Within (p.1-2*(xArm i:ℝ),p.2+s^2-2*(yArm i:ℝ)) (botArm s p i) := by
  intro z hz
  have h := (tile_square pos sm hz).near
  rw [show anchorArm s p E N i = (p.1-2*(xArm i:ℝ),p.2+s^2-2*(yArm i:ℝ)) by
    apply Prod.ext <;> simp [anchorArm,E,N]; ring] at h
  exact h

theorem arm_difference (ne : i ≠ j) :
    (xArm i:ℝ)+1 ≤ xArm j ∨ (xArm j:ℝ)+1 ≤ xArm i ∨
    (yArm i:ℝ)+1 ≤ yArm j ∨ (yArm j:ℝ)+1 ≤ yArm i := by
  have h : xArm i+1 ≤ xArm j ∨ xArm j+1 ≤ xArm i ∨ yArm i+1 ≤ yArm j ∨ yArm j+1 ≤ yArm i := by
    have k : i.val ≠ j.val := fun e => ne (Fin.ext e)
    unfold xArm yArm
    omega
  exact_mod_cast h

theorem top_disjoint (pos : 0 < s) (sm : s ≤ 1/10000) :
    Pairwise (fun i j => Apart (topArm s i) (topArm s j)) := by
  intro i j ne
  apply (top_box pos sm i).gap (top_box pos sm j)
  rcases arm_difference ne with h|h|h|h
  · exact .inl (by linarith)
  · exact .inr (.inl (by linarith))
  · exact .inr (.inr (.inl (by linarith)))
  · exact .inr (.inr (.inr (by linarith)))

theorem bot_disjoint (pos : 0 < s) (sm : s ≤ 1/10000) (p : V2) :
    Pairwise (fun i j => Apart (botArm s p i) (botArm s p j)) := by
  intro i j ne
  apply (bot_box pos sm p i).gap (bot_box pos sm p j)
  rcases arm_difference ne with h|h|h|h
  · exact .inr (.inl (by linarith))
  · exact .inl (by linarith)
  · exact .inr (.inr (.inr (by linarith)))
  · exact .inr (.inr (.inl (by linarith)))

theorem arm_side (i : Arm) : (xArm i:ℝ) = 4 ∨ (yArm i:ℝ) = 2 := by
  have h : xArm i = 4 ∨ yArm i = 2 := by unfold xArm yArm; omega
  exact_mod_cast h

theorem cross_disjoint (pos : 0 < s) (sm : s ≤ 1/10000) (x : |p.1| ≤ 1/10) (y : p.2 ≤ 0)
    (i j : Arm) : Apart (botArm s p i) (topArm s j) := by
  apply (bot_box pos sm p i).gap (top_box pos sm j)
  rcases arm_side i with a|a
  · exact .inl (by linarith [(abs_le.mp x).2,Nat.cast_nonneg (α := ℝ) (xArm j)])
  · exact .inr (.inr (.inl (by nlinarith [Nat.cast_nonneg (α := ℝ) (yArm j)])))

end VertexDecision.Lock.Plate
