import VertexDecision.TreeHingeMotion

noncomputable section
namespace VertexDecision.StrictTree
open Flare ContactOptions Variants Relation Filter _root_.Topology
open scoped Classical

variable {F V : Type} {T : Tree F} {p : V → V3} {u : F → V → Prop}
    {z : F → V → V2} {v : F → V} {d : Frame F V} {flag : Bool} {S : Finset F}

variable [Fintype F] [Fintype V] {a : V → V → Prop}
    {Ω : Set (F → V → V2)}

theorem Fit.step (h : Fit p u d flag T v S z)
    (sphere : PolyhedralSphere (FaceOn p u) p u a)
    (op : IsOpen Ω) (hz : z ∈ Ω) (i : F) (hi : i ≠ T.root) :
    ∃ y ∈ Ω, Fit p u d flag T v (insert i S) y := by
  obtain ⟨f,c,start,fixq,turn⟩ := h.local_turn sphere i hi
  let g (t : ℝ) (k : F) : V2 → V2 := if T.below i k then f t else id
  let w (t : ℝ) (k : F) := (g t k) ∘ z k
  have zero : w 0 = z := by
    funext k x
    by_cases b : T.below i k <;> simp [w,g,b,start]
  have cont (k x) : ContinuousAt (fun t => w t k x) 0 := by
    by_cases b : T.below i k
    · simpa [w,g,b] using c (z k x)
    simp [w,g,b,continuousAt_const]
  have all : ContinuousAt w 0 :=
    continuousAt_pi.mpr (fun k => continuousAt_pi.mpr (cont k))
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), w t ∈ Ω :=
    nhdsWithin_le_nhds (all.preimage_mem_nhds (op.mem_nhds (zero.symm ▸ hz)))
  obtain ⟨t,⟨iso,hit⟩,⟨up,gaps⟩,mem⟩ := (turn.and ((h.nearby w zero cont).and near)).exists
  have rigid (k : F) (x y : V2) : sq2 (g t k x - g t k y) = sq2 (x-y) := by
    unfold g
    split
    · exact iso x y
    rfl
  have region (k : F) :
      shape u (w t) k = convexHull ℝ (g t k '' corners u z k) := by
    rw [shape,corners,corners,Set.image_image]
    rfl
  have same (k : F) (ne : k ≠ i) (nr : k ≠ T.root) : g t (T.parent k) = g t k := by
    simp only [g,T.below_iff ne nr]
  have down : g t i = f t := by simp [g,show T.below i i from .refl]
  have top : g t (T.parent i) = id := by simp [g,T.below_parent hi]
  have exacti : shape u (w t) i ∩ shape u (w t) (T.parent i) = {w t i (v i)} := by
    rw [region,region,down,top,Set.image_id]
    change _ = {g t i (z i (v i))}
    rw [down,fixq]
    exact hit
  have apart (k : F) (nr : k ≠ T.root) :
      Disjoint (interior (shape u (w t) k)) (interior (shape u (w t) (T.parent k))) := by
    by_cases b : k = i
    · subst k
      exact single_interior exacti
    rw [region,region,same k b nr]
    exact move_apart (rigid k) (h.separate k _ (fun e => (T.down k nr).ne (congrArg T.rank e.symm)))
  refine ⟨w t,mem,?_,up,?_,gaps,?_,?_⟩
  · intro k x y l r
    exact (rigid k _ _).trans (h.rigid k x y l r)
  · intro k l ne
    by_cases b : T.adj k l
    · rcases b with ⟨n,rfl⟩|⟨n,rfl⟩
      · exact apart _ n
      exact (apart _ n).symm
    exact (gaps k l ne b).mono interior_subset interior_subset
  · intro k nr
    obtain ⟨l,r,e⟩ := h.meet k nr
    refine ⟨l,r,?_⟩
    change g t k (z k (v k)) = g t (T.parent k) (z (T.parent k) (v k))
    rw [← e]
    by_cases b : k = i
    · subst k
      rw [down,top,fixq]
      rfl
    rw [same k b nr]
  intro k m nr
  by_cases b : k = i
  · subst k
    exact exacti
  rw [region,region,same k b nr]
  exact move_inter (rigid k) (h.opened k ((Finset.mem_insert.mp m).resolve_left b) nr)

theorem Fit.finish (h : Fit p u d flag T v ∅ z)
    (sphere : PolyhedralSphere (FaceOn p u) p u a)
    (op : IsOpen Ω) (hz : z ∈ Ω) :
    ∃ y ∈ Ω, Fit p u d flag T v Finset.univ y := by
  suffices ∀ s : Finset F, ∃ y ∈ Ω, Fit p u d flag T v s y from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,hz,h⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx,g⟩ := ih
    by_cases b : i = T.root
    · refine ⟨x,hx,g.rigid,g.sign,g.separate,g.gap,g.meet,?_⟩
      intro k m n
      exact g.opened k ((Finset.mem_insert.mp m).resolve_left (fun e => n (e.trans b))) n
    exact g.step sphere op hx i b

end VertexDecision.StrictTree
