import VertexDecision.SelectionTree

noncomputable section
namespace VertexDecision.StrictTree
open Flare ContactOptions

private theorem length_pos {n : V2} (nz : n ≠ 0) : 0 < sq2 n := by
  unfold sq2 dot2
  have hn : n.1 ≠ 0 ∨ n.2 ≠ 0 := by
    by_contra! bad
    exact nz (Prod.ext bad.1 bad.2)
  rcases hn with h | h
  · nlinarith only [sq_pos_of_ne_zero h, sq_nonneg n.2]
  nlinarith only [sq_pos_of_ne_zero h, sq_nonneg n.1]

private theorem slopes {n w x y : V2} (nz : n ≠ 0) (eq : dot2 n x = dot2 n y)
    (d : dot2 w y < dot2 w x) :
    0 < Plane.det n w * (Plane.det n x - Plane.det n y) := by
  have h := mul_pos (length_pos nz) (sub_pos.mpr d)
  have k : Plane.det n w * (Plane.det n x - Plane.det n y) =
      sq2 n * (dot2 w x - dot2 w y) - dot2 n w * (dot2 n x - dot2 n y) := by
    unfold Plane.det sq2 dot2
    ring
  rwa [k,eq,sub_self,mul_zero,sub_zero]

variable {F V : Type} [Fintype F] [Fintype V] {p : V → V3} {u : F → V → Prop}
    {a : V → V → Prop} {z : F → V → V2}

theorem metric_not_flat (h : PolyhedralSphere (FaceOn p u) p u a)
    (m : StrictTree.Metric p u z) (i : F) : ¬ Flat (corners u z i) := by
  rintro ⟨n,r,nz,line⟩
  have ex := extreme_of_sphere h m
  have supports (v : V) (hv : u i v) :
      ∃ w, ∀ y, u i y → y ≠ v → dot2 w (z i y) < dot2 w (z i v) := by
    have gap : Gap (rest u z i v) {z i v} :=
      (gap_iff ((Set.toFinite _).image _) (Set.finite_singleton _)).mpr
        (by rw [convexHull_singleton,Set.disjoint_singleton_right]; exact (ex i v hv).2)
    obtain ⟨w,t,low,high⟩ := gap
    exact ⟨w,fun y hy ne => (low _ ⟨y,⟨hy,ne⟩,rfl⟩).trans (high _ rfl)⟩
  choose w hw using supports
  have diff (x y : V) (hx : u i x) (hy : u i y) (ne : x ≠ y) :
      ¬ (0 < Plane.det n (w x hx) ↔ 0 < Plane.det n (w y hy)) := by
    have eq := (line _ ⟨x,hx,rfl⟩).trans (line _ ⟨y,hy,rfl⟩).symm
    have s := mul_pos_iff.mp (slopes nz eq (hw _ hx _ hy ne.symm))
    have t := mul_pos_iff.mp (slopes nz eq.symm (hw _ hy _ hx ne))
    rcases s with ⟨s,j⟩|⟨s,j⟩ <;> rcases t with ⟨t,k⟩|⟨t,k⟩
    · linarith only [j,k]
    · exact fun e => t.not_gt (e.mp s)
    · exact fun e => s.not_gt (e.mpr t)
    linarith only [j,k]
  obtain ⟨x,hx⟩ := h.occupied i
  obtain ⟨y,v,yv,adj⟩ := h.twoSides x i hx
  obtain ⟨ey,hy⟩ := (adj y).mpr (.inl rfl)
  obtain ⟨ev,hv⟩ := (adj v).mpr (.inr rfl)
  have xy := diff x y hx hy (by rintro rfl; exact h.simple _ ey)
  have xv := diff x v hx hv (by rintro rfl; exact h.simple _ ev)
  have yv' := diff y v hy hv yv
  tauto

theorem hinge_halfplanes (h : PolyhedralSphere (FaceOn p u) p u a)
    (d : Development (FaceOn p u)) (i k : F) (ne : i ≠ k) :
    Halfplanes (corners u (placed p u d) i) (corners u (placed p u d) k) := by
  have m : StrictTree.Metric p u (placed p u d) :=
    fun j x y hx hy => d.rigid j _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  have eq (f : F) : polygon (FaceOn p u f) (d.place f) = shape u (placed p u d) f := by
    unfold polygon shape
    congr 1
    ext q
    constructor
    · rintro ⟨_,⟨v,b,rfl⟩,rfl⟩
      exact ⟨v,b,rfl⟩
    rintro ⟨v,b,rfl⟩
    exact ⟨p v,⟨v,b,rfl⟩,rfl⟩
  have s := d.apart i k ne
  rw [eq,eq] at s
  exact (((separation_iff _ _).mp s).resolve_left (metric_not_flat h m i)).resolve_left
    (metric_not_flat h m k)

end VertexDecision.StrictTree
