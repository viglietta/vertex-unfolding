import VertexDecision.FrameSide
noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Separation Slice Filter _root_.Topology
open scoped Classical

variable {I : Type} {v : I → V3} {P Q : Set I} {s t : Set V3}

theorem Span.order (g : Span v P) {i j} (a : i ∈ P) (b : j ∈ P) (ne : i ≠ j) :
    ∃ k, P = {i,j,k} ∧ Cell.turn (flatPlan v i) (flatPlan v j) (flatPlan v k) ≠ 0 := by
  obtain ⟨l,m,n,rfl,p⟩ := g
  have rev (x y z) : Cell.turn (flatPlan v x) (flatPlan v y) (flatPlan v z) ≠ 0 →
      Cell.turn (flatPlan v y) (flatPlan v x) (flatPlan v z) ≠ 0 := by
    intro h
    rw [← Cell.rotate (flatPlan v z),Slice.reverse (flatPlan v z),Cell.rotate]
    exact neg_ne_zero.mpr h
  have rot := p
  rw [Cell.rotate] at rot
  have rot' := rot
  rw [Cell.rotate] at rot'
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at a b
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;> try contradiction
  · exact ⟨_,rfl,p⟩
  · exact ⟨_,by ext; simp; tauto,rev _ _ _ rot'⟩
  · exact ⟨_,by ext; simp; tauto,rev _ _ _ p⟩
  · exact ⟨_,by ext; simp; tauto,rot⟩
  · exact ⟨_,by ext; simp; tauto,rot'⟩
  · exact ⟨_,by ext; simp; tauto,rev _ _ _ rot⟩

theorem Inner.away {x : V3} (p : Inner v P x) {i j}
    (a : i ∈ P) (b : j ∈ P) (ne : i ≠ j) (g : Span v P) :
    Cell.turn (flatPlan v i) (flatPlan v j) (xy x) ≠ 0 := by
  obtain ⟨k,rfl,e⟩ := g.order a b ne
  let l := onLine (v i) (v j)
  have z : l.atPt (v k) ≠ 0 := fun h => e ((line_turn _ _ _).symm.trans h)
  let t := ratio l (l.atPt (v k))
  have f : t.atPt (v k) = 1 := (ratio_eval _ _ _).trans (div_self z)
  have pos : 0 < t.atPt x := by
    apply p t
    · simp [planar,t,l,ratio,onLine]
    · intro u h
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl|rfl|rfl
      · simp [t,l]
      · simp [t,l]
      · rw [f]; exact zero_le_one
    · exact ⟨k,by simp,by rw [f]; exact zero_lt_one⟩
  intro h
  have zero : l.atPt x = 0 := (line_turn _ _ _).trans h
  exact pos.ne' (by simp [t,zero])

def Rich (v : I → V3) (P : Set I) (s : Set V3) := v '' P ⊆ s ∨ ∃ x ∈ s, Inner v P x

theorem Rich.off (p : Rich v P s) (g : Span v P) {i j}
    (a : i ∈ P) (b : j ∈ P) (ne : i ≠ j) :
    ∃ x ∈ s, Cell.turn (flatPlan v i) (flatPlan v j) (xy x) ≠ 0 := by
  rcases p with all|⟨x,m,k⟩
  · obtain ⟨k,e,f⟩ := g.order a b ne
    exact ⟨v k,all ⟨k,by rw [e];simp,rfl⟩,f⟩
  exact ⟨x,m,k.away a b ne g⟩

end VertexDecision.Cap.Patch
