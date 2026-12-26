import VertexDecision.DiskShortStrictOrder

namespace VertexDecision.DiskSection.ShortBand.Profile.Path
open Flare StrictTree

variable {o : Index} {g : Fin 3} {f k : ShortBand.Panel} {D : ShortBand.Panel → Pt → V2} {v : Pt}

private theorem companions (g : Fin 3) (i : Index) :
    ∃ a b, a ≠ b ∧ has g (side i) a ∧ has g (cap i) a ∧
      has g (side i) b ∧ has g (cap i) b :=
  ⟨band i,band (next i),by simp [band,(next_ne i).symm],.inl rfl,.inl rfl,
    .inr rfl,.inr rfl⟩

theorem consecutive_shared (g : Fin 3) (o : Index) {u w : Slot} (e : no u + 1 = no w) :
    ∃ a b, a ≠ b ∧ has g (order o u) a ∧ has g (order o w) a ∧
      has g (order o u) b ∧ has g (order o w) b := by
  obtain ⟨i,k⟩ := u
  obtain ⟨j,l⟩ := w
  change 4*i.val + k.val + 1 = 4*j.val + l.val at e
  by_cases h : i = j
  · subst j
    have alt : (k=0 ∧ l=1) ∨ (k=1 ∧ l=2) ∨ (k=2 ∧ l=3) := by omega
    rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact companions g (beginAt o i.val)
    · exact ⟨tip,band (next (beginAt o i.val)),by simp [tip,band],rfl,rfl,.inr rfl,.inl rfl⟩
    obtain ⟨a,b,n,r,s,t,u⟩ := companions g (next (beginAt o i.val))
    exact ⟨a,b,n,s,r,u,t⟩
  have step : i.val+1 = j.val := by omega
  obtain ⟨rfl,rfl⟩ : k = 3 ∧ l = 0 := by omega
  change ∃ a b, a ≠ b ∧ has g (side (next (beginAt o i.val))) a ∧
    has g (side (beginAt o j.val)) a ∧ has g (side (next (beginAt o i.val))) b ∧
    has g (side (beginAt o j.val)) b
  rw [← step,advance]
  let m := next (next (beginAt o i.val))
  exact ⟨base (orig g m),band m,by simp [base,band],⟨rfl,.inr rfl⟩,⟨rfl,.inl rfl⟩,
    .inr rfl,.inl rfl⟩

theorem adjacent_shared (g : Fin 3) (h : (tree o).adj f k) (v : Pt) :
    ∃ w, v ≠ w ∧ has g f w ∧ has g k w := by
  obtain ⟨u,rfl⟩ := (order_bij o).2 f
  obtain ⟨w,rfl⟩ := (order_bij o).2 k
  rcases (tree_adj o u w).mp h with e|e
  · obtain ⟨a,b,n,r,s,t,p⟩ := consecutive_shared g o e
    by_cases eq : v = a
    · exact ⟨b,eq.symm ▸ n,t,p⟩
    exact ⟨a,eq,r,s⟩
  obtain ⟨a,b,n,r,s,t,p⟩ := consecutive_shared g o e
  by_cases eq : v = a
  · exact ⟨b,eq.symm ▸ n,p,t⟩
  exact ⟨a,eq,s,r⟩

theorem link_shared (h : Exact (has g) D (tree o)) (ne : f ≠ k)
    (m : Link (has g) D f k v) :
    ∃ w, v ≠ w ∧ has g f w ∧ has g k w := by
  refine adjacent_shared (o:=o) g ?_ v
  by_contra nope
  have x : D f v ∈ convexHull ℝ (StrictTree.corners (has g) D f) :=
    subset_convexHull ℝ _ ⟨v,m.1,rfl⟩
  have y : D k v ∈ convexHull ℝ (StrictTree.corners (has g) D k) :=
    subset_convexHull ℝ _ ⟨v,m.2.1,rfl⟩
  exact Set.disjoint_left.mp ((h f k ne).2 nope) x (m.2.2.symm ▸ y)

end VertexDecision.DiskSection.ShortBand.Profile.Path
