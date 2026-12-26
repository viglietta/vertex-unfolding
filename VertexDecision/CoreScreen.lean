import VertexDecision.DiskSurface

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Separation Filter _root_.Topology
open scoped Classical

variable {V T P B U : Type} {j : T}
variable {L : Outline V T P} {special : P} {sel : Nonroot j → Fin 3}
variable {order : Ordinary P sel → Bool}
variable [Fintype P] [Fintype T]
variable {C : Walls.Base L.perm B U} {count : Fintype.card T + 2 = Fintype.card (Option P)}
variable {p q : CoreV V P B sel → V3}

theorem CoreGeometry.strict (h : L.CoreGeometry special sel order C count p)
    (f : CoreF U P sel) (e : UnitDisk P sel) (i k : Fin 3) (ne : i ≠ k)
    (a : L.coreUses special sel order C count f (socket sel e i))
    (b : L.coreUses special sel order C count f (socket sel e k)) :
    StrictEdge {x | L.coreFace special sel order C count p f x}
      (rimPos sel p e i) (rimPos sel p e k) := by
  have edge : L.coreEdge special sel order C count (socket sel e i) (socket sel e k) :=
    .inr ⟨e,_,_,.inl (.boundary i k ne),rfl,rfl⟩
  obtain ⟨l,ha,hb,z⟩ := h.convex f _ _ edge a b
  refine ⟨⟨_,a,rfl⟩,⟨_,b,rfl⟩,l,ha,hb,?_⟩
  rintro _ ⟨v,d,rfl⟩ x y
  exact z v d (fun eq => x (congrArg p eq)) (fun eq => y (congrArg p eq))

theorem CoreGeometry.kept (h : L.CoreGeometry special sel order C count q)
    (inj : Function.Injective p) (f : CoreF U P sel) (e : UnitDisk P sel)
    (g : V3 → V3) (val : ∀ x, g (p x) = q x)
    (im : g '' {x | L.coreFace special sel order C count p f x} =
      {x | L.coreFace special sel order C count q f x}) :
    KeptEdges g {x | L.coreFace special sel order C count p f x}
      (Set.range (rimPos sel p e)) := by
  rintro _ ⟨u,a,rfl⟩ ⟨i,hi⟩ _ ⟨v,b,rfl⟩ ⟨k,hk⟩ ne
  have m : socket sel e i = u := inj hi
  have n : socket sel e k = v := inj hk
  subst u v
  rw [im,val,val]
  exact h.strict f e i k (by rintro rfl; contradiction) a b

theorem stableCore [Fintype V] [Fintype B] [Fintype U]
    {H : ℝ} (M : ℝ) (inj : Function.Injective p)
    (pop : ∀ f, ∃ x, L.coreUses special sel order C count f x)
    (low : ∀ x, (p x).2.2 ≤ H)
    (height : ∀ e i, (rimPos sel p e i).2.2 = H)
    {α : Type} {μ : Filter α} (move : α → CoreV V P B sel → V3)
    (lim : ∀ x, Tendsto (fun t => move t x) μ (𝓝 (p x))) :
    ∀ᶠ t in μ, L.CoreGeometry special sel order C count (move t) →
      ∀ f e, Compatible H {x | L.coreFace special sel order C count p f x}
        (Set.range (rimPos sel p e)) → Screen M {x | L.coreFace special sel order C count (move t) f x}
        (Set.range (rimPos sel (move t) e)) := by
  let g (t : α) := Function.extend p (move t) id
  have val (t : α) (x) : g t (p x) = move t x := inj.extend_apply _ _ _
  have tend (y) : Tendsto (fun t => g t y) μ (𝓝 y) := by
    by_cases h : ∃ x, p x = y
    · obtain ⟨x,rfl⟩ := h
      simp only [val]
      exact lim x
    · simp only [g,Function.extend, dite_eq_right h, id_eq]
      exact tendsto_const_nhds
  let F (a : CoreV V P B sel → V3) (f) := {x | L.coreFace special sel order C count a f x}
  have step (f e) : ∀ᶠ t in μ, L.CoreGeometry special sel order C count (move t) →
      Compatible H (F p f) (Set.range (rimPos sel p e)) →
      Screen M (F (move t) f) (Set.range (rimPos sel (move t) e)) := by
    by_cases ok : Compatible H (F p f) (Set.range (rimPos sel p e))
    case neg => exact Eventually.of_forall (fun _ _ no => (ok no).elim)
    have fin : (F p f).Finite := (Set.finite_range p).subset (by
      rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩)
    obtain ⟨x,hx⟩ := pop f
    have yes := ok.stable M fin (Set.finite_range _) ⟨_,x,hx,rfl⟩
      (by rintro _ ⟨v,_,rfl⟩; exact low v)
      (by rintro _ ⟨i,rfl⟩; exact height e i) g tend
    filter_upwards [yes] with t a h _
    have im : g t '' F p f = F (move t) f := by
      ext y
      constructor
      · rintro ⟨_,⟨v,b,rfl⟩,rfl⟩
        exact ⟨v,b,(val t v).symm⟩
      · rintro ⟨v,b,rfl⟩
        exact ⟨_,⟨v,b,rfl⟩,val t v⟩
    have rim : g t '' Set.range (rimPos sel p e) = Set.range (rimPos sel (move t) e) := by
      rw [← Set.range_comp]
      simp only [Function.comp_def,rimPos,val]
      rfl
    have flat : FlatFace (g t '' F p f) := im.symm ▸ h.planar f
    have z := a flat (h.kept inj f e _ (val t) im)
    rwa [im,rim] at z
  filter_upwards [eventually_all.mpr fun f => eventually_all.mpr (step f)] with t a h f e
  exact a f e h

end VertexDecision.Cap.Outline
