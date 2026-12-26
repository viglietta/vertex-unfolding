import VertexDecision.ThirtySix

noncomputable section
namespace VertexDecision.Variants
open Flare ContactOptions StrictTree

variable {F V : Type} {p : V → V3} {u : F → V → Prop}
    {d : Frame F V} {a : V → V → Prop} {z : F → V → V2}

theorem corner_unique (h : Extreme u z) {i : F} {v w : V}
    (l : u i v) (r : u i w) (e : z i v = z i w) : v = w := by
  by_contra ne
  exact (h i v l).2 (subset_convexHull ℝ _ ⟨w,⟨r,Ne.symm ne⟩,e.symm⟩)

theorem common_label (x : Extreme u z) (m : MatchingPoints u z)
    {i k : F} {v w : V} (ne : i ≠ k) (l : u i v) (r : u k w)
    (e : z i v = z k w) : v = w ∧ Link u z i k v := by
  have h : z i v ∈ shape u z i ∩ shape u z k :=
    ⟨subset_convexHull ℝ _ ⟨v,l,rfl⟩,subset_convexHull ℝ _ ⟨w,r,e.symm⟩⟩
  rcases m i k ne with sep|⟨s,⟨si,sk,eq⟩,hit⟩
  · exact (Set.disjoint_left.mp sep h.1 h.2).elim
  rw [hit] at h
  have g : z i v = z i s := h
  have l' := corner_unique x l si g
  have r' := corner_unique x r sk (e.symm.trans (g.trans eq))
  obtain rfl := l'.trans r'.symm
  exact ⟨rfl,l,r,e⟩

theorem matched_planar (x : Extreme u z) (m : MatchingPoints u z) :
    InPlane d z (contacts u z) := by
  intro v w i k l r ne _ _ _ _ _ first second equal _ _
  exact common_label x m ne first.1 second.1 equal

theorem planar_optional [Fintype F] [Fintype V]
    (sphere : PolyhedralSphere (FaceOn p u) p u a) (faceUp : Bool) :
    Unfolds ⟨faceUp,false,false,true,true,false⟩ d p u ↔
    Unfolds ⟨faceUp,false,false,false,true,false⟩ d p u := by
  constructor
  · rintro ⟨D,c,⟨j,g,up,_⟩,r⟩
    exact ⟨D,c,⟨j,g,up,by simp⟩,r⟩
  rintro ⟨D,c,⟨_,_,up,_⟩,r⟩
  have metric : StrictTree.Metric p u (placed p u D) :=
    fun i v w l s => D.rigid i _ _ ⟨v,l,rfl⟩ ⟨w,s,rfl⟩
  have e := extreme_of_sphere sphere metric
  exact ⟨D,c,⟨contacts _ _,OrdinaryPolicy.all_contacts sphere.distinct D c,up,
    by simp,by simp,fun _ => matched_planar e (r.1 rfl)⟩,r⟩

end VertexDecision.Variants
