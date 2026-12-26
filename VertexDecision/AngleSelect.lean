import VertexDecision.AngleRank
import VertexDecision.DiskRational

namespace VertexDecision.DiskSection.Angle
open Flare DiskArms Tilt
variable {D F : Type} [Fintype D] [DecidableEq D]
    {walls : F → V3 → Prop} {v : D → Fin 3 → V3} {r : D → ℝ}

theorem correct (m : ℚ) (u : D → Fin 3 → P3)
    (g : Spacing m (slots D) walls v r) (p : SortedBy m v r)
    (eq : ∀ d i, real3 (u d i) = v d i) :
    Spacing m (slots D) walls v (fun i => (assign m u i:ℝ)) ∧
      (∀ i, SmallRat (Nat.card D+1) (assign m u i:ℝ)) ∧
      (∀ i, (assign m u i:ℝ) ∈ rationals) := by
  let k := selected m u
  have mp : 0 < (m:ℝ) := by linarith [g.big]
  have exists' := feasible_ok mp p eq
  have a : k ∈ feasible m u := by
    unfold k selected
    rw [dite_eq_left exists']
    exact Finset.min'_mem _ _
  obtain ⟨_,lim,distinct,bounds⟩ := Finset.mem_filter.mp a
  have c (i) : (assign m u i:ℝ) = ((below u k i).card:ℝ)+1 := by
    simp [assign,score,k]
  refine ⟨⟨g.big,g.many,fun i => ?_,fun i j e => ?_,g.mounted,g.screens,fun i j e => ?_⟩,
    fun i => ?_,fun i => ?_⟩
  · rw [c,slots]
    exact ⟨le_add_of_nonneg_left (by positivity),
      add_le_add_left (Nat.cast_le.mpr (Finset.card_le_univ _)) _⟩
  · unfold assign
    exact_mod_cast distinct i j e
  · have h : score u k i + 1 ≤ score u k j := by unfold assign at e;exact_mod_cast e
    refine ⟨(k:ℝ),?_,fun l z => ?_⟩
    · rw [← count_cast]
      exact_mod_cast lim
    have t : (atAngle (u i l) (split (count D) (score u k i)) k:ℝ)
        < atAngle (u j z) (split (count D) (score u k i)) k := by
      exact_mod_cast bounds i j h l z
    rw [atAngle_cast,atAngle_cast,eq,eq,split_cast,count_cast] at t
    exact t
  · rw [c,Nat.card_eq_fintype_card]
    exact ((SmallRat.count _).mono (Finset.card_le_univ _)).add (SmallRat.one 0)
  exact ⟨_,rfl⟩

end VertexDecision.DiskSection.Angle

namespace VertexDecision.DiskSection.Angle
open Flare Tilt

variable {D F : Type} [DecidableEq D]

def listed (nodes : List D) (all : ∀ i, i ∈ nodes) (m : ℚ) (u : D → Fin 3 → P3) : D → ℚ :=
  let _ : Fintype D := Fintype.ofList nodes all
  assign m u

theorem listed_correct [Fintype D] {walls : F → V3 → Prop}
    {v : D → Fin 3 → V3} {r : D → ℝ}
    (nodes : List D) (all : ∀ i, i ∈ nodes) (m : ℚ) (u : D → Fin 3 → P3)
    (g : Spacing m (slots D) walls v r) (p : SortedBy m v r)
    (eq : ∀ d i, real3 (u d i) = v d i) :
    let z := listed nodes all m u
    Spacing m (slots D) walls v (fun i => (z i:ℝ)) ∧
      (∀ i, SmallRat (Nat.card D+1) (z i:ℝ)) ∧
      (∀ i, (z i:ℝ) ∈ rationals) := by
  have h : listed nodes all m u = assign m u := by
    unfold listed
    exact congrArg (fun f => @assign D f _ m u) (Subsingleton.elim _ _)
  rw [h]
  exact correct m u g p eq

end VertexDecision.DiskSection.Angle
