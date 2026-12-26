import VertexDecision.TreeHingeStep

noncomputable section
namespace VertexDecision.StrictTree
open Flare ContactOptions Variants Relation Filter _root_.Topology
open scoped Classical

variable {F V : Type} {T : Tree F} {p : V → V3} {u : F → V → Prop}
    {z : F → V → V2} {v : F → V} {d : Frame F V} {flag : Bool} {S : Finset F}

variable [Fintype F] [Fintype V] {a : V → V → Prop}
    {Ω : Set (F → V → V2)} {j : V → F → F → Prop} {y : F → V → V2}

omit [Fintype V] in
theorem Fit.groups (h : Fit p u d flag T v Finset.univ y)
    (old : Groups u z j) (full : Full u z T)
    (saved : ∀ i, i ≠ T.root → j (v i) i (T.parent i)) :
    Groups u y (fun q i k => j q i k ∧ Link u y i k q) := by
  refine ⟨fun q i e => ⟨old.reflexive _ _ e,e,e,rfl⟩,?_,?_,fun _ _ _ e => e.2,?_⟩
  · exact fun _ _ _ e => ⟨old.symmetric _ _ _ e.1,e.2.2.1,e.2.1,e.2.2.2.symm⟩
  · exact fun _ _ _ _ e f => ⟨old.transitive _ _ _ _ e.1 f.1,e.2.1,f.2.2.1,e.2.2.2.trans f.2.2.2⟩
  intro x k
  induction old.connected x k with
  | refl => exact .refl
  | @tail b c _ e ih =>
    by_cases r : b = c
    · subst c
      exact ih
    obtain ⟨q,t⟩ := e
    have adj := (full b c r).mpr (contact_meets ⟨q,old.matchAt _ _ _ t⟩)
    rcases adj with ⟨n,rfl⟩|⟨n,rfl⟩
    · exact ih.tail ⟨_,saved _ n,h.meet _ n⟩
    obtain ⟨l,r,t⟩ := h.meet _ n
    exact ih.tail ⟨_,old.symmetric _ _ _ (saved _ n),r,l,t.symm⟩

omit [Fintype V] [Fintype F] in
theorem surface_kept (old : Groups u z j) (full : Full u z T) (s : OnSurface d j) :
    OnSurface d (fun q i k => j q i k ∧ Link u y i k q) := by
  intro q i k l r a b c e f
  have t := s _ _ _ _ _ a b c e.1 f.1
  have joined (x : F) (m : j q i x) : z i q ∈ shape u z x := by
    obtain ⟨_,r,w⟩ := old.matchAt _ _ _ m
    exact subset_convexHull ℝ _ ⟨q,r,w.symm⟩
  have h := (old.matchAt _ _ _ t).1
  have tri := no_three full (joined i (old.reflexive q i h)) (joined k t) (joined l e.1)
  rcases tri with eq|eq|eq
  · exact (a.ne (congrArg (d.around q) eq)).elim
  · exact (b.ne (congrArg (d.around q) eq)).elim
  exact ((a.trans b).ne (congrArg (d.around q) eq.symm)).elim

theorem dense (sphere : PolyhedralSphere (FaceOn p u) p u a)
    (D : Development (FaceOn p u)) (policy : Policy)
    (localOK : LocalRules policy d u (placed p u D))
    (full : Full u (placed p u D) T)
    (op : IsOpen Ω) (hz : placed p u D ∈ Ω) :
    ∃ E : Development (FaceOn p u), E.connected ∧ placed p u E ∈ Ω ∧
      Exact u (placed p u E) T ∧
      Accept {policy with tree := true, points := true} d u (placed p u E) := by
  let z := placed p u D
  obtain ⟨j,old,sign,surf,_⟩ := localOK
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 4) sphere.size)
  have kept (i : F) : ∃ q, i ≠ T.root → j q i (T.parent i) := by
    by_cases b : i = T.root
    · exact ⟨k,fun n => (n b).elim⟩
    obtain ⟨v,h⟩ := old.forced full (a:=i) (b:=T.parent i) (.inl ⟨b,rfl⟩)
    exact ⟨v,fun _ => h⟩
  choose v saved using kept
  have start : Fit p u d policy.faceUp T v ∅ z := by
    refine ⟨fun i r s hr hs => D.rigid i _ _ ⟨r,hr,rfl⟩ ⟨s,hs,rfl⟩,sign,?_,?_,
      fun i hi => old.matchAt _ _ _ (saved i hi),by simp⟩
    · have eq (i : F) : shape u z i = polygon (FaceOn p u i) (D.place i) := by
        unfold shape polygon
        congr 1
        ext q
        constructor
        · rintro ⟨v,m,e⟩
          exact ⟨_,⟨v,m,rfl⟩,e⟩
        rintro ⟨_,⟨v,m,rfl⟩,e⟩
        exact ⟨v,m,e⟩
      intro i l ne
      rw [eq,eq]
      exact D.apart _ _ ne
    intro i l ne bad
    exact Classical.byContradiction fun h => bad ((full i l ne).mpr h)
  obtain ⟨y,hy,h⟩ := start.finish sphere op hz
  obtain ⟨E,c,r⟩ := ETR.Hinge.witness sphere.distinct (conditions_of_exact h.rigid h.full)
  refine ⟨E,c,?_⟩
  rw [show placed p u E = y from funext fun i => funext (r i)]
  have g := h.groups old full saved
  have both := (exact_iff_both T).mp h.full
  have automatic := tree_order both.2 g d
  exact ⟨hy,h.full,⟨_,g,h.sign,fun b => surface_kept old full (surf b),
    fun _ => automatic.1,fun _ => automatic.2⟩,fun _ => both.1,fun _ => ⟨T,both.2⟩⟩

end VertexDecision.StrictTree
