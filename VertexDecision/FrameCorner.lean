import VertexDecision.FrameTrace

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Separation Slice Filter _root_.Topology
open scoped Classical

variable {I : Type} {v : I → V3} {P Q : Set I} {s t : Set V3}

theorem Span.wide (a : Span v P) (i : I) : ¬P ⊆ {i} := by
  obtain ⟨u,w,y,rfl,k⟩ := a
  intro h
  have p : u = i := h (by simp)
  have q : w = i := h (by simp)
  rw [p,q] at k
  simp [Cell.turn,Plane.det] at k

theorem fixed_hull {F : V3 → Prop} {x y : V3} (one : ∀ z, F z → z = y)
    (h : Hull F x) : x = y := by
  induction h with
  | vertex m => exact one _ m
  | between d _ _ _ _ a b =>
    rw [a,b,← add_smul,sub_add_cancel,one_smul]

theorem Cover.extreme (a : Cover v P s) {i} (mem : i ∈ P) :
    Extreme s (v i) := by
  intro x y hx hy d hd he e
  obtain ⟨l,p,m⟩ := a.tri.tile.mask {i}
  have nn (j) (h : j ∈ P) : 0 ≤ l.atPt (v j) := by rw [m j h]; split <;> simp
  obtain ⟨j,hj,nj⟩ := Set.not_subset.mp (a.tri.wide i)
  have pos : 0 < l.atPt (v j) := by rw [m j hj,ite_eq_right nj]; simp
  have k (z) (hz : z ∈ s) : 0 ≤ l.atPt z ∧ (l.atPt z = 0 → z = v i) := by
    rcases a.inside z hz with ⟨b,hb,rfl⟩|inside
    · refine ⟨nn b hb,fun g => ?_⟩
      by_cases b0 : b ∈ ({i} : Set I)
      · exact congrArg v (show b = i from b0)
      rw [m b hb,ite_eq_right b0] at g
      exact (one_ne_zero g).elim
    have zpos := inside l p nn ⟨_,hj,pos⟩
    exact ⟨zpos.le,fun h => (zpos.ne' h).elim⟩
  have ax := Hull.high (q := fun z => z = v i) l k hx
  have ay := Hull.high (q := fun z => z = v i) l k hy
  have v0 := m i mem
  rw [ite_eq_left (Set.mem_singleton _),← e,affine] at v0
  have zero : l.atPt x = 0 := by
    apply le_antisymm _ ax.1
    exact nonpos_of_mul_nonpos_right (by linarith only [v0,mul_nonneg hd.le ay.1]) (sub_pos.mpr he)
  exact fixed_hull (fun _ b => b) (ax.2 zero)

theorem Cover.touch (a : Cover v P s) (b : Span v Q) (ne : ¬ P ⊆ Q)
    (meet : Meet (flatPlan v) P Q)
    (one : ∀ x ∈ s, x ∈ v '' (P ∩ Q) → ∀ y ∈ s, y ∈ v '' (P ∩ Q) → x = y) :
    VertexOnly s (v '' Q) := by
  intro x hx hy
  have z := a.restrict ne hx (meet _ (a.project hx) (b.cover.project hy))
  have claim (p : V3) (w : Hull (fun y => y ∈ s ∧ y ∈ v '' (P ∩ Q) ∧ ¬Inner v P y) p) :
      ∃ i ∈ P ∩ Q, v i = p := by
    have get : ∃ y ∈ s, y ∈ v '' (P ∩ Q) := by
      induction w with
      | vertex u => exact ⟨_,u.1,u.2.1⟩
      | between _ _ _ _ _ h _ => exact h
    obtain ⟨y,m,n⟩ := get
    have eq : p = y := fixed_hull (fun _ h => one _ h.1 h.2.1 y m n) w
    exact eq.symm ▸ n
  obtain ⟨i,h,rfl⟩ := claim _ z
  exact ⟨a.extreme h.1,b.cover.extreme h.2⟩

end VertexDecision.Cap.Patch
