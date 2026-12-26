import VertexDecision.DiskShortRoofLayout
import VertexDecision.OrientedMountGrowth

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

open Cap.Links
variable {D E : Type} {m : Dock D E} {M B : ℝ} {t' : D → ℝ} {N : ℕ}
    {u v w : End E} {d f : D}

variable {U : Type} [Fintype D]
abbrev CoreFace (U E : Type) := VertexDecision.Shell.Core U E
abbrev Deck (U E D : Type) := CoreFace U E ⊕ D × ShortBand.Panel

variable (m : Dock D E) (slot : End E → Index) (A : StrictTree.Tree U)
local notation "Lane" => Deck U E D

def tier (d : D) : ℝ := 100*((Fintype.card D - m.depth d:ℕ):ℝ)

def sideOrder (d : D) := Profile.Path.tree (slot (entry m d))

def height : Lane → ℝ
  | .inl (.inl u) => A.rank u - A.rank A.root
  | .inl (.inr none) => 1
  | .inl (.inr (some e)) => if e = m.s then 1 else tier m (target m e) + 2
  | .inr (d,i) => tier m d + 3 + (sideOrder m slot d).rank i

def stem : Lane → Lane
  | .inl (.inl u) => .inl (.inl (A.parent u))
  | .inl (.inr none) => .inl (.inl A.root)
  | .inl (.inr (some e)) => if e = m.s then .inl (.inl A.root)
    else .inr (m.G.port (source m e),side (slot (source m e)))
  | .inr (d,i) => if i = (sideOrder m slot d).root
    then .inl (Seats.exterior m.s (entry m d)) else .inr (d,(sideOrder m slot d).parent i)

theorem narrow (o : Index) (i : ShortBand.Panel) :
    0 ≤ (Profile.Path.tree o).rank i ∧ (Profile.Path.tree o).rank i ≤ 43 := by
  have bound : ∀ v, Profile.Path.no v ≤ 43 := by decide
  exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (bound (Profile.Path.serial o i)) |>.trans_eq
    (by norm_num)⟩

theorem tier_nonneg (d : D) : 0 ≤ tier m d := by unfold tier; positivity

theorem tier_lt {e : E} (ne : e ≠ m.s) :
    tier m (m.G.port (source m e)) + 100 ≤ tier m (target m e) := by
  have lt := Garden.count_from (source_go ne)
  have a : ((Fintype.card D - m.depth (m.G.port (source m e)) : ℕ) : ℝ)+1 ≤
      ((Fintype.card D - m.depth (target m e) : ℕ):ℝ) := by exact_mod_cast lt
  unfold tier
  linarith only [a]

theorem head_rank (d : D) :
    height m slot A (.inl (Seats.exterior m.s (entry m d))) ≤ tier m d + 2 := by
  have big : 1 ≤ tier m d + 2 := by linarith only [tier_nonneg m d]
  unfold Seats.exterior
  split
  · exact big
  change (if (entry m d).1 = m.s then 1 else tier m (target m (entry m d).1) + 2) ≤ _
  split
  · exact big
  rename_i h
  have e : outward m (opp (entry m d)) := ⟨h,by simpa using addressed m d⟩
  simpa only [opp_edge,opp_opp,arrive] using
    (congrArg (fun i => tier m i+2) (target_of e)).le

def tree : StrictTree.Tree Lane where
  root := .inl (.inl A.root)
  parent := stem m slot A
  rank := height m slot A
  down := by
    rintro ((i|(_|e))|⟨d,i⟩) ne
    · simpa [stem,height] using A.down i (fun h => ne (by rw [h]))
    · simp [stem,height]
    · by_cases h : e = m.s
      · simp [stem,h,height]
      simp only [stem,ite_eq_right h]
      rw [height,height,ite_eq_right h]
      have a : (sideOrder m slot (m.G.port (source m e))).rank (side (slot (source m e))) ≤ 43 :=
        (narrow _ _).2
      linarith only [tier_lt m h,a]
    · by_cases h : i = (sideOrder m slot d).root
      · rw [stem,ite_eq_left h,height]
        have a : 0 ≤ (sideOrder m slot d).rank i := (narrow _ _).1
        linarith only [head_rank m slot A d,a]
      rw [stem,ite_eq_right h,height,height]
      exact add_lt_add_right ((sideOrder m slot d).down i h) _

end VertexDecision.DiskSection.ShortBand.Profile.Roof
