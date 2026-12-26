import Bridge.Rim

namespace Bridge.Hinge

open ConvexUnfolding.SectionI.H1Cert
open Bridge.Column

def adj (child parent : Nat → Nat) (es : List Nat) (a b : Nat) : Prop :=
  ∃ e ∈ es, (child e = a ∧ parent e = b) ∨ (child e = b ∧ parent e = a)

private theorem adj_sym {child parent : Nat → Nat} {es : List Nat} {a b : Nat}
    (h : adj child parent es a b) : adj child parent es b a := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.symm⟩

def Pair {α : Type} (i j x y : α) : Prop := (i = x ∧ j = y) ∨ (i = y ∧ j = x)

private theorem Pair.matching {i j x y u v : Nat}
    (p : Pair i j x y) (q : Pair i j u v) : Pair x y u v := by
  rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact q
  · rcases q with ⟨h, k⟩ | ⟨h, k⟩
    · exact .inr ⟨k,h⟩
    · exact .inl ⟨k,h⟩

structure Index (T : Triangle → Prop) (kept : Nat → Nat → Prop)
    (faces : List Nat) (child parent : Nat → Nat) (es : List Nat) where
  num : Triangle → Nat
  member : ∀ f, T f → num f ∈ faces
  inject : ∀ {f g}, T f → T g → num f = num g → f = g
  left : Nat → Nat
  right : Nat → Nat
  row : ∀ e ∈ es, ∃ f g, Dual.Adj corner kept T f g ∧
    num f = child e ∧ num g = parent e
  label : ∀ f g x y, T f → T g → f ≠ g → x ≠ y →
    corner f x → corner f y → corner g x → corner g y → kept x y →
    ∃ e ∈ es, Pair (left e) (right e) x y ∧ Pair (child e) (parent e) (num f) (num g)

namespace Index

variable {T : Triangle → Prop} {kept : Nat → Nat → Prop} {faces es : List Nat}
  {child parent : Nat → Nat} (i : Index T kept faces child parent es)

private theorem liftEdge {a b : Nat} (edge : adj child parent es a b) :
    ∃ f g, Dual.Adj corner kept T f g ∧ i.num f = a ∧ i.num g = b := by
  obtain ⟨e, he, dir⟩ := edge
  obtain ⟨f, g, h, hf, hg⟩ := i.row e he
  rcases dir with ⟨ca, pb⟩ | ⟨cb, pa⟩
  · exact ⟨f, g, h, hf.trans ca, hg.trans pb⟩
  · exact ⟨g, f, Dual.adj_symm h, hg.trans pa, hf.trans cb⟩

theorem liftPath {a b : Nat} (path : SingleCut.Reach (adj child parent es) a b)
    {f g : Triangle} (hf : T f) (hg : T g)
    (fa : i.num f = a) (gb : i.num g = b) :
    Dual.Reach corner kept T f g := by
  induction path generalizing f with
  | refl =>
    rw [i.inject hf hg (fa.trans gb.symm)]
    exact .refl _
  | step edge _ ih =>
    obtain ⟨u, v, h, ha, hb⟩ := i.liftEdge edge
    rw [i.inject hf h.1 (fa.trans ha.symm)]
    exact Dual.reach_trans (Dual.reach_single h) (ih h.2.1 hb gb)

include i in
theorem conn (connected : ∀ a ∈ faces, ∀ b ∈ faces,
    SingleCut.Reach (adj child parent es) a b) :
    Dual.Conn corner kept T := by
  intro f g hf hg
  exact i.liftPath (connected _ (i.member f hf) _ (i.member g hg)) hf hg rfl rfl

theorem avoid {e x y : Nat} (mark : Pair (i.left e) (i.right e) x y)
    {f g : Triangle} (path : Dual.Reach corner (Dual.delE kept x y) T f g) :
    SingleCut.Reach (adj child parent (es.filter (fun j => j != e))) (i.num f) (i.num g) := by
  induction path with
  | refl => exact .refl _
  | @tail b c _ edge ih =>
    obtain ⟨hb, hc, ne, u, v, uv, bu, bv, cu, cv, huv, fwd, rev⟩ := edge
    obtain ⟨j, hj, phys, nums⟩ := i.label b c u v hb hc ne uv bu bv cu cv huv
    have diff : j ≠ e := by
      intro eq
      subst j
      exact (phys.matching mark).elim fwd rev
    exact ih.trans (.single ⟨j, List.mem_filter.mpr ⟨hj, by simp [diff]⟩, nums⟩)

include i in
theorem forest (acyclic : ∀ e ∈ es,
    ¬ SingleCut.Reach (adj child parent (es.filter (fun j => j != e)))
      (child e) (parent e)) :
    Dual.Forest corner kept T := by
  intro f g x y hf hg ne xy fx fy gx gy hinge path
  obtain ⟨e, he, phys, nums⟩ := i.label f g x y hf hg ne xy fx fy gx gy hinge
  have avoidPath := i.avoid phys path
  apply acyclic e he
  rcases nums with ⟨u, v⟩ | ⟨u, v⟩
  · rw [u,v]
    exact avoidPath
  · rw [u,v]
    exact avoidPath.reverse adj_sym

end Index
end Bridge.Hinge
