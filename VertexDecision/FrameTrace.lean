import VertexDecision.PatchTile

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Separation Slice Filter _root_.Topology
open scoped Classical

variable {I : Type} {v : I → V3} {P Q : Set I} {s t : Set V3}

def Span (v : I → V3) (P : Set I) :=
  ∃ a b c, P = {a,b,c} ∧ Cell.turn (flatPlan v a) (flatPlan v b) (flatPlan v c) ≠ 0

def Inner (v : I → V3) (P : Set I) (x : V3) :=
  ∀ l : Form, planar l → (∀ i ∈ P, 0 ≤ l.atPt (v i)) →
    (∃ i ∈ P, 0 < l.atPt (v i)) → 0 < l.atPt x

structure Cover (v : I → V3) (P : Set I) (s : Set V3) : Prop where
  tri : Span v P
  within : ∀ x ∈ s, xy x ∈ convexHull ℝ (flatPlan v '' P)
  inside : ∀ x ∈ s, x ∈ v '' P ∨ Inner v P x

theorem Span.tile (a : Span v P) : Tile v P (· ∈ v '' P) := by
  obtain ⟨i,j,k,rfl,h⟩ := a
  exact Tile.basic _ _ _ h

theorem Span.cover (a : Span v P) : Cover v P (v '' P) :=
  ⟨a,a.tile.within,fun _ h => .inl h⟩

namespace Cover

theorem mono (a : Cover v P s) (h : t ⊆ s) : Cover v P t :=
  ⟨a.tri,fun _ m => a.within _ (h m),fun _ m => a.inside _ (h m)⟩

theorem project (h : Cover v P s) {x : V3} (hx : Hull (· ∈ s) x) :
    xy x ∈ convexHull ℝ (flatPlan v '' P) := by
  induction hx with
  | vertex a => exact h.within _ a
  | between d hd he _ _ i j =>
    exact convex_convexHull ℝ _ i j (sub_nonneg.mpr he.le) hd.le (by ring)

theorem restrict (h : Cover v P s) (ne : ¬P ⊆ Q)
    {x : V3} (hx : Hull (· ∈ s) x) (whereAt : xy x ∈ convexHull ℝ (flatPlan v '' (P ∩ Q))) :
    Hull (fun y => y ∈ s ∧ y ∈ v '' (P ∩ Q) ∧ ¬ Inner v P y) x := by
  classical
  obtain ⟨l,p,e⟩ := h.tri.tile.mask Q
  have nonneg (i) (hi : i ∈ P) : 0 ≤ l.atPt (v i) := by
    rw [e i hi]
    split <;> simp
  obtain ⟨j,hj,nj⟩ := Set.not_subset.mp ne
  have strict : 0 < l.atPt (v j) := by rw [e j hj,ite_eq_right nj]; norm_num
  have k {x} (a : Inner v P x) := a l p nonneg ⟨_,hj,strict⟩
  have bound : 0 ≤ -lifted l (xy x) := by
    apply (Slice.high _ (Slice.neg (lifted_flat l)) _ Set.univ _ whereAt).1
    rintro _ ⟨i,⟨a,b⟩,rfl⟩
    refine ⟨?_,fun _ => Set.mem_univ _⟩
    unfold flatPlan
    rw [lifted_xy p,e i a,ite_eq_left b]
    simp
  rw [lifted_xy p] at bound
  have keep (y) (hy : y ∈ s) : 0 ≤ l.atPt y ∧
      (l.atPt y = 0 → y ∈ s ∧ y ∈ v '' (P ∩ Q) ∧ ¬ Inner v P y) := by
    rcases h.inside y hy with ⟨i,m,rfl⟩|a
    · refine ⟨nonneg _ m,fun b => ⟨hy,⟨i,⟨m,?_⟩,rfl⟩,fun z => (k z).ne' b⟩⟩
      by_contra ng
      rw [e i m,ite_eq_right ng] at b
      exact one_ne_zero b
    exact ⟨(k a).le,fun e => ((k a).ne' e).elim⟩
  have hyp := Hull.high (q := fun y => y ∈ s ∧ y ∈ v '' (P ∩ Q) ∧ ¬ Inner v P y) l keep hx
  exact hyp.2 (le_antisymm (neg_nonneg.mp bound) hyp.1)

theorem miss (a : Cover v P s) (b : Cover v Q t) (ne : ¬P ⊆ Q)
    (meet : Meet (flatPlan v) P Q) (own : ∀ y ∈ s, Inner v P y)
    {x : V3} (hs : Hull (· ∈ s) x) (ht : Hull (· ∈ t) x) : False := by
  have z := a.restrict ne hs (meet _ (a.project hs) (b.project ht))
  clear hs ht
  induction z with
  | vertex m => exact m.2.2 (own _ m.1)
  | between _ _ _ _ _ u _ => exact u

end Cover
end VertexDecision.Cap.Patch
