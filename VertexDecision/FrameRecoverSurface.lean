import VertexDecision.FrameRecoverOrder
import VertexDecision.PolicyCompact

namespace VertexDecision.FrameRecover
open Flare Rim Relation ETR

variable {V W F G : Type}

theorem two_pull (n : V ≃ W) {a : V → Prop} {b : W → Prop} (eq : ∀ x, a x ↔ b (n x))
    (h : ExactlyTwo b) : ExactlyTwo a := by
  obtain ⟨i,j,k,t⟩ := h
  obtain ⟨i,rfl⟩ := n.surjective i
  obtain ⟨j,rfl⟩ := n.surjective j
  refine ⟨i,j,fun e => k (congrArg n e),fun x => ?_⟩
  rw [eq,t,n.injective.eq_iff,n.injective.eq_iff]

theorem path_pull (n : V ≃ W) {a : V → V → Prop} {b : W → W → Prop} {x y : V}
    (eq : ∀ i j, a i j ↔ b (n i) (n j)) (h : ReflTransGen b (n x) (n y)) :
    ReflTransGen a x y := by
  have t := ReflTransGen.lift (p := a) n.symm (fun i j h => (eq _ _).mpr
    (by simpa only [Equiv.apply_symm_apply] using h)) _ _ h
  simpa only [Function.onFun,Equiv.symm_apply_apply] using t

variable [Fintype V] [Fintype F] [Fintype W] [Fintype G]
    {u : F → V → Prop} {v : G → W → Prop} {p : V → V3} {q : W → V3} {b : W → W → Prop}

theorem sphere_pull (e : F ≃ G) (n : V ≃ W)
    (inc : ∀ i j, u i j ↔ v (e i) (n j)) (pos : ∀ j, p j = q (n j))
    (h : PolyhedralSphere (FaceOn q v) q v b) :
    PolyhedralSphere (FaceOn p u) p u (byRows u) := by
  have adj (i j : V) : byRows u i j ↔ b (n i) (n j) := by
    rw [byRows_resp e n inc,byRows_eq h]
  have face := face_resp e n inc pos
  refine ⟨?_,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j k
    rw [pos,pos] at k
    exact n.injective (h.distinct k)
  · intro f
    rw [← face]
    exact h.planar _
  · intro f
    obtain ⟨i,k⟩ := h.occupied (e f)
    obtain ⟨j,rfl⟩ := n.surjective i
    exact ⟨j,(inc _ _).mpr k⟩
  · intro i
    obtain ⟨f,k⟩ := h.surface (n i)
    obtain ⟨g,rfl⟩ := e.surjective f
    exact ⟨g,(inc _ _).mpr k⟩
  · exact fun i k => h.simple _ ((adj _ _).mp k)
  · exact fun i j k => (adj _ _).mpr (h.both _ _ ((adj _ _).mp k))
  · exact fun i f k => two_pull n (fun j => and_congr (adj i j) (inc f j))
      (h.twoSides _ _ ((inc _ _).mp k))
  · intro f i j fi fj
    exact path_pull n (fun x y => and_congr (adj x y) (and_congr (inc f x) (inc f y)))
      (h.boundary _ _ _ ((inc _ _).mp fi) ((inc _ _).mp fj))
  · intro f i j ij fi fj
    obtain ⟨l,t,w,r⟩ := h.convex _ _ _ ((adj _ _).mp ij) ((inc _ _).mp fi) ((inc _ _).mp fj)
    rw [pos,pos]
    refine ⟨l,t,w,fun k fk ki kj => ?_⟩
    rw [pos]
    exact r _ ((inc _ _).mp fk) (n.injective.ne ki) (n.injective.ne kj)
  · intro f g x
    rw [← face,← face]
    exact h.proper _ _ _
  · intro f g i j r t fi fj gi gj
    obtain ⟨w,k⟩ := h.shared _ _ _ _ (e.injective.ne r) (n.injective.ne t)
      ((inc _ _).mp fi) ((inc _ _).mp fj) ((inc _ _).mp gi) ((inc _ _).mp gj)
    exact ⟨(adj _ _).mpr w,fun x fx gx =>
      (k _ ((inc _ _).mp fx) ((inc _ _).mp gx)).imp (fun l => n.injective l) (fun l => n.injective l)⟩
  · intro f g i j r t fi fj gi gj
    rw [← face,← face]
    exact h.nonflat _ _ _ _ (e.injective.ne r) (n.injective.ne t)
      ((inc _ _).mp fi) ((inc _ _).mp fj) ((inc _ _).mp gi) ((inc _ _).mp gj)
  · exact fun i j k => two_pull e (fun f => and_congr (inc f i) (inc f j))
      (h.closed _ _ ((adj _ _).mp k))
  · intro i x y hx hy
    have ok (z : F ⊕ V) : linkNodes u (byRows u) i z →
        linkNodes v b (n i) ((e.sumCongr n) z) := by
      cases z with
      | inl f => exact (inc f i).mp
      | inr j => exact (adj i j).mp
    exact path_pull (e.sumCongr n) (links_resp e n inc adj i)
      (h.links _ _ _ (ok x hx) (ok y hy))
  · exact fun i j => path_pull n adj (h.connected _ _)
  · classical
    let t : {z : V × V // byRows u z.1 z.2} ≃ {z : W × W // b z.1 z.2} :=
      (n.prodCongr n).subtypeEquiv (fun z => adj z.1 z.2)
    rw [Fintype.card_congr n,Fintype.card_congr e,Fintype.card_congr t]
    exact h.euler
  · rw [Fintype.card_congr n]
    exact h.size
  intro i j k l ik il jk jl
  apply path_pull n _ (h.threeConnected _ _ _ _ (n.injective.ne ik) (n.injective.ne il)
    (n.injective.ne jk) (n.injective.ne jl))
  intro x y
  simp only [adj,ne_eq,n.injective.eq_iff]

theorem table_sphere (t : Table) (h : t.valid) :
    PolyhedralSphere (FaceOn (spatial ∘ t.coordinates.get) t.includes)
      (spatial ∘ t.coordinates.get) t.includes (byRows t.includes) := by
  obtain ⟨P,presents,valid⟩ := h
  obtain ⟨z,⟨e⟩⟩ := presents.read_ok
  rw [← PolicyPrint.includes_eq t z]
  exact sphere_pull (q := spatial ∘ P.coord) (v := P.uses) e.face e.node e.uses (fun i => congrArg spatial (e.coord i)) valid

end VertexDecision.FrameRecover
