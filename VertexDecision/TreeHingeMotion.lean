import VertexDecision.TreeHinge
import VertexDecision.TreeMotion
import VertexDecision.HingeOpen
import VertexDecision.HingePrep

noncomputable section
namespace VertexDecision.StrictTree
open Flare ContactOptions Variants Relation Filter _root_.Topology
open scoped Classical

variable {F V : Type} {T : Tree F} {p : V → V3} {u : F → V → Prop}
    {z : F → V → V2} {v : F → V} {d : Frame F V} {flag : Bool} {S : Finset F}

variable [Fintype F] [Fintype V] {a : V → V → Prop}

theorem Fit.nearby (h : Fit p u d flag T v S z)
    (w : ℝ → F → V → V2) (start : w 0 = z)
    (cont : ∀ i k, ContinuousAt (fun t => w t i k) 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (flag = true → Up d (w t)) ∧
      (∀ i k, i ≠ k → ¬T.adj i k → Disjoint (shape u (w t) i) (shape u (w t) k)) := by
  subst z
  apply Eventually.and
  · by_cases b : flag = true
    · have each (i : F) : ∀ᶠ t : ℝ in 𝓝 0,
          let (l,r,s) := d.triple i
          0 < Plane.det (w t i r - w t i l) (w t i s - w t i l) := by
        let l := (d.triple i).1
        let r := (d.triple i).2.1
        let s := (d.triple i).2.2
        have c : ContinuousAt (fun t => Plane.det (w t i r - w t i l) (w t i s - w t i l)) 0 := by
          unfold Plane.det
          exact ((cont i r).sub (cont i l)).fst.mul ((cont i s).sub (cont i l)).snd |>.sub
            (((cont i r).sub (cont i l)).snd.mul ((cont i s).sub (cont i l)).fst)
        exact c.tendsto.eventually (lt_mem_nhds (h.sign b i))
      exact ((eventually_all.mpr each).filter_mono nhdsWithin_le_nhds).mono (fun _ e _ => e)
    exact Eventually.of_forall fun _ r => (b r).elim
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro k
  by_cases n : i ≠ k ∧ ¬ T.adj i k
  · have w' := disjoint_motion (a:=u i) (b:=u k) (g:=fun t => w t i)
      (h:=fun t => w t k) (cont i) (cont k) (h.gap i k n.1 n.2)
    exact w'.mono fun _ e _ _ => e
  exact Eventually.of_forall fun _ r s => (n ⟨r,s⟩).elim

theorem Fit.local_turn (h : Fit p u d flag T v S z)
    (sphere : PolyhedralSphere (FaceOn p u) p u a)
    (i : F) (hi : i ≠ T.root) :
    ∃ f : ℝ → V2 → V2, (∀ x, ContinuousAt (fun t => f t x) 0) ∧
      (∀ x, f 0 x = x) ∧ (∀ t, f t (z i (v i)) = z i (v i)) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, (∀ x y, sq2 (f t x - f t y) = sq2 (x-y)) ∧
      convexHull ℝ (f t '' (corners u z i)) ∩ shape u z (T.parent i) = {z i (v i)} := by
  have ne : T.parent i ≠ i := fun eq => (T.down _ hi).ne (congrArg T.rank eq)
  have sep := (separation_iff _ _).mp (h.separate _ _ ne)
  have line := (sep.resolve_left (metric_not_flat sphere h.rigid _)).resolve_left
    (metric_not_flat sphere h.rigid _)
  obtain ⟨l,r,e⟩ := h.meet i hi
  obtain ⟨non,out⟩ := extreme_of_sphere sphere h.rigid i (v i) l
  rw [split_corner u z l,split_corner u z r,← e] at line
  obtain ⟨f,c,b,q,m⟩ := open_hinge ((Set.toFinite _).image _) non out line
  refine ⟨f,c,b,q,?_⟩
  filter_upwards [m] with t ht
  refine ⟨ht.1,?_⟩
  rw [Set.inter_comm,shape,split_corner u z l,split_corner u z r,← e]
  exact ht.2

end VertexDecision.StrictTree
