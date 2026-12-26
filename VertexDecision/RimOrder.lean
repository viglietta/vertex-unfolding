import VertexDecision.DiskMount

noncomputable section
namespace VertexDecision.DiskSection
open Flare Filter DiskArms Separation _root_.Topology
open scoped Classical

variable {D J : Type} {u : D → Fin 3 → V3}

def Before (u : D → Fin 3 → V3) (i j : D) :=
  ∀ a b, (u i a).2.1 < (u j b).2.1

def RowOrder (u : D → Fin 3 → V3) :=
  ∀ i j, i ≠ j → Before u i j ∨ Before u j i

theorem Before.trans {i j k : D} (a : Before u i j) (b : Before u j k) : Before u i k :=
  fun p q => (a p 0).trans (b 0 q)

theorem Before.asymm {i j : D} (a : Before u i j) (b : Before u j i) : False :=
  lt_irrefl _ ((a.trans b) 0 0)

variable [Fintype D]

def predecessors (u : D → Fin 3 → V3) (i : D) :=
  Finset.univ.filter (fun j => Before u j i)

def rank (u : D → Fin 3 → V3) (i : D) : ℝ := ((predecessors u i).card : ℝ)+1
def slots (D : Type) [Fintype D] : ℝ := Fintype.card D + (1:ℝ)

theorem Before.lt {i j : D} (a : Before u i j) : rank u i + 1 ≤ rank u j := by
  have h : predecessors u i ⊂ predecessors u j := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ?_
    · intro k m
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp m).2.trans a⟩
    · exact ⟨i,by simp [predecessors,a],fun e => lt_irrefl _ ((Finset.mem_filter.mp e).2 0 0)⟩
  have l := Finset.card_lt_card h
  unfold rank
  exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt l) 1

theorem rank_index (u : D → Fin 3 → V3) (i : D) : 1 ≤ rank u i ∧ rank u i ≤ slots D := by
  unfold rank slots
  exact ⟨le_add_of_nonneg_left (by positivity),
    add_le_add_left (Nat.cast_le.mpr (Finset.card_le_univ _)) _⟩

theorem RowOrder.ranked (a : RowOrder u) (i j : D) (n : i ≠ j) :
    rank u i + 1 ≤ rank u j ∨ rank u j + 1 ≤ rank u i :=
  (a i j n).imp Before.lt Before.lt

theorem RowOrder.sorted (a : RowOrder u) (i j : D) (h : rank u i + 1 ≤ rank u j) :
    Before u i j := by
  have n : i ≠ j := by rintro rfl; linarith
  exact (a i j n).resolve_right fun e => by linarith [e.lt]

theorem RowOrder.retained {μ : Filter J} {H : ℝ} (a : RowOrder u)
    (height : ∀ i j, (u i j).2.2 = H) (v : J → D → Fin 3 → V3)
    (c : ∀ i j, Tendsto (fun x => v x i j) μ (𝓝 (u i j))) :
    ∀ᶠ x in μ, ∀ i j, rank u i + 1 ≤ rank u j → ∀ k l,
      let f := driftPlane (barrier (slots D) (rank u i))
      f.atPt (v x i k) < f.atPt (v x j l) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases e : rank u i + 1 ≤ rank u j
  · simp only [e,true_implies]
    refine eventually_all.mpr fun k => eventually_all.mpr fun l => ?_
    let z := barrier (slots D) (rank u i)
    have t (p : D) (k : Fin 3) :
        Tendsto (fun x => (driftPlane z).atPt (v x p k)) μ (𝓝 ((u p k).2.1-z*H)) := by
      have rise : Tendsto (fun x => (v x p k).2.2) μ (𝓝 H) := by
        rw [← height p k]
        exact (c p k).snd_nhds.snd_nhds
      simpa [driftPlane,Flare.Sections.Form.atPt,sub_eq_add_neg] using
        ((c p k).snd_nhds.fst_nhds.sub ((tendsto_const_nhds (x := z)).mul rise))
    exact (t i k).eventually_lt (t j l) (sub_lt_sub_right (a.sorted i j e k l) _)
  · exact Eventually.of_forall fun _ h => (e h).elim

end VertexDecision.DiskSection
