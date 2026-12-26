import VertexDecision.TopWalls

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Patch Separation
open Flare.Sections (Form)
open scoped Classical

variable {V T P : Type} {r : T}
variable {L : Outline V T P} {special : P} {sel : Nonroot r → Fin 3}
variable {order : Ordinary P sel → Bool} {v : Corner V T P → V3} {R : Cladding P sel}

theorem sheet_zero {i : Raw T P} {x} (p : L.uses special i x) :
    (sheet v (L.roof special i)).atPt (v x) = 0 := by
  rcases p with rfl|rfl|rfl <;> simp [sheet]

theorem no_intact_pair {G : Links T (Nonroot r)} (a : L.Hits G sel) (t : G.Tree)
    {i j : Join r P} {x y : Corner V T P} (ne : x ≠ y)
    (a₁ : L.uses special (chosen sel i) x) (a₂ : L.uses special (chosen sel i) y)
    (b₁ : L.uses special (chosen sel j) x) (b₂ : L.uses special (chosen sel j) y) : i = j := by
  have one {c : Join r P} {z : High T P} (h : L.uses special (chosen sel c) (.inr z)) :
      ∃ b : Bool, let τ := L.roof special (chosen sel c)
        (if b then τ.a else τ.b) = z := by
    unfold uses at h
    rw [L.chosen_triangle special G sel a c] at h ⊢
    rcases h with e|e|e
    · exact ⟨true,(Sum.inr.inj e).symm⟩
    · exact ⟨false,(Sum.inr.inj e).symm⟩
    cases e
  have equal {z : High T P} (p : L.uses special (chosen sel i) (.inr z))
      (q : L.uses special (chosen sel j) (.inr z)) : i = j := by
    obtain ⟨b,u⟩ := one p
    obtain ⟨c,w⟩ := one q
    exact (Prod.mk.inj (L.intact_distinct special G sel a t (a₁ := (b,i)) (a₂ := (c,j))
      (u.trans w.symm))).2
  rcases x with x|x <;> rcases y with y|y
  · unfold uses Triangle.has at a₁ a₂
    grind
  · exact equal a₂ b₂
  · exact equal a₁ b₁
  · exact equal a₁ b₁

namespace Decked
variable (g : L.Decked special sel order v R)
include g

theorem flat (f : Piece P sel) : FlatFace {x | L.roofFace special sel order v R f x} := by
  rcases f with j|⟨k,c⟩
  · rw [intact_as_image]
    refine ⟨sheet v (L.roof special (chosen sel j)),?_,?_⟩
    · rintro _ ⟨i,k,rfl⟩
      exact sheet_zero (L := L) (special := special) k
    · let τ := L.roof special (chosen sel j)
      exact ⟨above (v (.inr τ.a)) (v (.inr τ.b)) (v τ.c) 0 1,
        above_off (g.sign (chosen sel j) false) 0 one_pos⟩
  · rw [g.cell_face]
    exact (g.good c).flat k

theorem convex (chart : Chart P sel) (f : Piece P sel) (x y : Vertex V P sel)
    (e : L.allEdges special sel order chart (.inl x) (.inl y))
    (a : L.holds special sel order f x) (b : L.holds special sel order f y) :
    ∃ l : Form, l.atPt (topPos v R x) = 0 ∧ l.atPt (topPos v R y) = 0 ∧
      ∀ z, L.holds special sel order f z → z ≠ x → z ≠ y → 0 < l.atPt (topPos v R z) := by
  have ne : x ≠ y := fun h => L.upper_simple special sel order chart _ (h ▸ e)
  rcases f with j|⟨k,c⟩
  · obtain ⟨p,h,rfl⟩ := a
    obtain ⟨q,i,rfl⟩ := b
    let test (x : Corner V T P) : ℝ := if x = p ∨ x = q then 0 else 1
    let τ := L.roof special (chosen sel j)
    obtain ⟨l,_,u,w,m⟩ := interpolate (v (.inr τ.a)) (v (.inr τ.b)) (v τ.c)
      (g.sign (chosen sel j) false) (test (.inr τ.a)) (test (.inr τ.b)) (test τ.c)
    have key (a) (h : L.uses special (chosen sel j) a) : l.atPt (topPos v R (corner a)) = test a := by
      rw [on_corner]
      rcases h with rfl|rfl|rfl
      · exact u
      · exact w
      · exact m
    refine ⟨l,by rw [key p h]; simp [test],by rw [key q i];simp [test],?_⟩
    rintro _ ⟨z,k,rfl⟩ x y
    rw [key z k]
    simp [test,show z ≠ p from fun t => x (congrArg _ t),show z ≠ q from fun t => y (congrArg _ t)]
  · obtain ⟨p,h,rfl⟩ := a
    obtain ⟨q,i,rfl⟩ := b
    obtain ⟨l,u,w,m⟩ := (g.good c).convex k p q
      (L.piece_step special sel order chart c k h i e)
    rw [g.on_stamp,g.on_stamp]
    refine ⟨l,u,w,?_⟩
    rintro _ ⟨z,b,rfl⟩ x y
    rw [g.on_stamp]
    exact m _ b (fun t => x (congrArg _ t)) (fun t => y (congrArg _ t))

theorem mixed (j : Join r P) (c : Ordinary P sel) (k : Row) (e : edgeSide k) :
    Across (L.roofFace special sel order v R (.inl j))
      (L.roofFace special sel order v R (.inr (k,c))) := by
  rw [intact_as_image,g.cell_face]
  apply (R.frame c).across_of_apex (R.cuts c) (g.short c) e _ (g.upright c j)
  rintro _ ⟨i,h,rfl⟩
  exact sheet_zero (L := L) (special := special) h

theorem seam {G : Links T (Nonroot r)} (hit : L.Hits G sel) (tree : G.Tree)
    {f p : Piece P sel} {x y : Vertex V P sel} (nf : f ≠ p) (ne : x ≠ y)
    (a : L.holds special sel order f x) (b : L.holds special sel order f y)
    (c : L.holds special sel order p x) (e : L.holds special sel order p y) :
    Across (L.roofFace special sel order v R f) (L.roofFace special sel order v R p) ∨
      Across (L.roofFace special sel order v R p) (L.roofFace special sel order v R f) := by
  by_cases same : source sel f = source sel p
  · rcases p with j|⟨k,m⟩
    · exact (nf (source_intact sel same)).elim
    obtain ⟨i,rfl⟩ := source_cell sel (c := m) same
    rw [g.cell_face,g.cell_face]
    exact .inl ((g.good m).nonflat i k (fun h => nf (by rw [h])))
  obtain ⟨u,rfl⟩ := L.old_shared special sel order same a c
  obtain ⟨w,rfl⟩ := L.old_shared special sel order same b e
  rcases f with j|⟨k,m⟩ <;> rcases p with i|⟨l,n⟩
  · have eq : j = i := no_intact_pair hit tree (fun h => ne (congrArg _ h))
      (L.project special sel order a) (L.project special sel order b)
      (L.project special sel order c) (L.project special sel order e)
    exact (nf (congrArg _ eq)).elim
  · exact .inl (g.mixed _ _ _ (L.old_edge_side special sel order c))
  · exact .inr (g.mixed _ _ _ (L.old_edge_side special sel order a))
  · have s := L.old_edge_side special sel order a
    have t := L.old_edge_side special sel order c
    rw [g.cell_face,g.cell_face]
    rcases g.skew m n (fun h => same (congrArg Subtype.val h)) with h|h
    · exact .inl (h.across _ _ (g.short m) (g.short n) s t)
    · exact .inr (h.across _ _ (g.short n) (g.short m) t s)

end Decked
end VertexDecision.Cap.Outline
