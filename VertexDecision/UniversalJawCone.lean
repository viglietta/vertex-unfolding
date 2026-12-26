import VertexDecision.UniversalJawControl
import VertexDecision.UniversalWriteArray

noncomputable section
namespace VertexDecision.Universal.Jaw
open Flare Ten.End UniversalWrite
open Lock.Plate (rectangle)

variable {d δ h : ℝ} {z v : V2}

set_option maxHeartbeats 1800000 in
theorem limit (a : Range d δ) (left : Bool) (e : z ∈ vertices d δ false left) :
    0 ≤ Lock.Plate.hand left*z.1 ∧
    (1/20000000000)*z.2 ≤ Lock.Plate.hand left*z.1 ∧ z.2 ≤ 21/10 := by
  obtain ⟨y,l,rfl⟩ := e
  change y ∈ Set.range (outline d δ left) at l
  obtain ⟨i,rfl⟩ := l
  have p := mul_pos (mul_pos a.bend_pos a.positive)
    (show 0 < 1-τ δ by linarith only [a.tiny])
  have q : H d δ * τ δ * (1 - τ δ) ≤ 1/10000000000000000 * τ δ :=
    (mul_le_of_le_one_right (mul_pos a.bend_pos a.positive).le
      (by linarith only [a.positive])).trans (mul_le_mul_of_nonneg_right a.bend_hi a.positive.le)
  have r := mul_nonneg a.pos.le a.bend_pos.le
  have s := mul_le_mul_of_nonneg_left a.bend_hi a.pos.le
  cases left <;> fin_cases i <;>
    norm_num [toBoard,Lock.Plate.hand,outline,lower,lip,rise,shape,expand,jawR,jawL,
      front,lowerR,lowerL,frac,bend,Fin.reduceFinMk,Fin.reduceAdd] <;>
    repeat' first | apply And.intro |
      linarith only [a.pos,a.small,a.bend_hi,a.bend_pos,a.tiny,a.positive,p,q,r,s]

theorem narrow (pos : 0 < h) (sm : h ≤ 1/10^16)
    (dx : |v.1| ≤ 1/10000000000) (lo : 99 ≤ v.2) (hi : v.2 ≤ 101)
    (pt : z ∈ rectangle h v) : |z.1| ≤ (1/40000000000)*z.2 := by
  obtain ⟨a,ha,rfl⟩ := pt
  obtain ⟨dl,dr⟩ := abs_le.mp dx
  rcases Lock.Plate.bar_points pos sm ha with rfl|rfl|⟨l,r,m⟩
  · simp [Lock.Plate.footpath,Lock.place]
  · simp [Lock.Plate.footpath,Lock.E,Lock.place]
    linarith
  have ax : |a.1*v.1| ≤ 4/5*(1/10000000000) := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ a.1)]
    exact mul_le_mul r dx (abs_nonneg _) (by norm_num)
  have bx : |a.2*v.2| ≤ 2*Lock.Plate.thin*101 := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ v.2)]
    exact mul_le_mul m hi (by linarith) (by unfold Lock.Plate.thin; norm_num)
  have by' : |a.2*v.1| ≤ 2*Lock.Plate.thin*(1/10000000000) := by
    rw [abs_mul]
    exact mul_le_mul m dx (abs_nonneg _) (by unfold Lock.Plate.thin; norm_num)
  have height := mul_le_mul_of_nonneg_right l (by linarith : 0 ≤ v.2)
  simp only [Lock.Plate.footpath,Lock.place,Lock.perp,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_le,Lock.Plate.thin] at ax bx by' ⊢
  constructor <;> linarith

end VertexDecision.Universal.Jaw
