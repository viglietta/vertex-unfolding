import VertexDecision.FrameTriple

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Separation Slice Filter _root_.Topology
open scoped Classical

variable {I : Type} {v : I → V3} {P Q : Set I} {s t : Set V3}

theorem Cover.protect {H : ℝ} (a : Cover v P s) (b : Span v Q) (ne : ¬ P ⊆ Q) (rn : ¬ Q ⊆ P)
    (meet : Meet (flatPlan v) P Q) (room : Rich v P s)
    (top : ∀ x ∈ s, x.2.2 ≤ H) (high : ∀ i ∈ Q, (v i).2.2 = H)
    (axis : Set.InjOn (fun i => (v i).1) Q) : Compatible H s (v '' Q) := by
  by_cases h : ∀ x ∈ s, x ∈ v '' (P ∩ Q) → ∀ y ∈ s, y ∈ v '' (P ∩ Q) → x = y
  · exact .inl (((a.mono (t := Separation.High H s) fun _ k => k.1)).touch b ne meet
      (fun x u e y w g => h x u.1 e y w.1 g))
  push Not at h
  obtain ⟨_,pa,⟨i,⟨pi,qi⟩,rfl⟩,_,pb,⟨j,⟨pj,qj⟩,rfl⟩,k⟩ := h
  have ij : i ≠ j := fun e => k (congrArg v e)
  obtain ⟨m,eq,tri⟩ := b.order qi qj ij
  have outside : m ∉ P := by
    intro e
    apply rn
    rw [eq]
    exact Set.insert_subset pi (Set.insert_subset pj (Set.singleton_subset_iff.mpr e))
  have rim : v '' Q = Rim (v i) (v j) (v m) := by simp [eq,Rim]
  obtain ⟨y,py,off⟩ := room.off a.tri pi pj ij
  refine .inr ⟨v i,v j,v m,y,rim,fun e => ij (axis qi qj e.symm),tri,pa,pb,py,?_⟩
  rw [high i qi]
  rcases (top y py).eq_or_lt with e|e
  · refine .inr ⟨e,?_⟩
    apply different_halves (a := flatPlan v i) (b := flatPlan v j)
      (c := flatPlan v m) (w := xy y) (convex_convexHull ℝ (flatPlan v '' P))
      (a.within _ pa) (a.within _ pb) (a.within _ py) tri off
    intro z g u
    have onQ : z ∈ convexHull ℝ (flatPlan v '' Q) := by simpa [eq] using u
    have line (w) (mem : w ∈ flatPlan v '' (P ∩ Q)) : Cell.turn (flatPlan v i) (flatPlan v j) w = 0 := by
      obtain ⟨p,⟨p1,p2⟩,rfl⟩ := mem
      rw [eq] at p2
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at p2
      rcases p2 with rfl|rfl|rfl
      · exact Slice.start _ _
      · exact Slice.finish _ _
      exact (outside p1).elim
    have hz := meet z g onQ
    have pos := (Slice.high _ (Slice.through _ _) _ Set.univ
      (fun x m => ⟨(line x m).ge,fun _ => Set.mem_univ _⟩) hz).1
    have neg := (Slice.high _ (Slice.neg (Slice.through _ _)) _ Set.univ
      (fun x m => ⟨neg_nonneg.mpr (line x m).le,fun _ => Set.mem_univ _⟩) hz).1
    exact le_antisymm (neg_nonneg.mp neg) pos
  exact .inl e

end VertexDecision.Cap.Patch
