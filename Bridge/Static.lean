import Bridge.Hinge

namespace Bridge.Hinge

open ConvexUnfolding.SectionI.H1Cert
open Bridge.Column

structure Full (T : Triangle → Prop) (faces : List Nat) (first second : Nat → Nat)
    (es : List Nat) where
  num : Triangle → Nat
  cover : ∀ i, i ∈ faces ↔ ∃ f, T f ∧ num f = i
  inj : ∀ f g, T f → T g → num f = num g → f = g
  left : Nat → Nat
  right : Nat → Nat
  row : ∀ e ∈ es, ∃ f g, T f ∧ T g ∧ f ≠ g ∧
    num f = first e ∧ num g = second e ∧ left e ≠ right e ∧
    corner f (left e) ∧ corner f (right e) ∧ corner g (left e) ∧ corner g (right e)
  label : ∀ f g x y, T f → T g → f ≠ g → x ≠ y →
    corner f x → corner f y → corner g x → corner g y →
    ∃ e ∈ es, Pair (left e) (right e) x y ∧ Pair (first e) (second e) (num f) (num g)
  unique : ∀ e ∈ es, ∀ j ∈ es, Pair (left e) (right e) (left j) (right j) → e = j

namespace Full

variable {T : Triangle → Prop} {faces es : List Nat} {first second : Nat → Nat}
    (F : Full T faces first second es)

def kept (h : List Bool) (x y : Nat) : Prop :=
  ∃ e ∈ es, h.getD e false = true ∧ Pair (F.left e) (F.right e) x y

theorem sym (h : List Bool) : Dual.Symm (F.kept h) := by
  rintro x y ⟨e, he, bit, p⟩
  exact ⟨e, he, bit, Or.symm p⟩

include F in
theorem inside (e : Nat) (he : e ∈ es) : first e ∈ faces ∧ second e ∈ faces := by
  obtain ⟨f, g, hf, hg, _, fa, gb, _⟩ := F.row e he
  exact ⟨(F.cover _).mpr ⟨f, hf, fa⟩, (F.cover _).mpr ⟨g, hg, gb⟩⟩

private theorem same {e j x y : Nat} (he : e ∈ es) (hj : j ∈ es)
    (p : Pair (F.left e) (F.right e) x y) (q : Pair (F.left j) (F.right j) x y) : e = j := by
  apply F.unique e he j hj
  rcases q with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact p
  · exact Or.symm p

def index (h : List Bool) :
    Index T (F.kept h) faces first second (es.filter (fun i => h.getD i false)) where
  num := F.num
  member := fun f hf => (F.cover _).mpr ⟨f, hf, rfl⟩
  inject := fun {f g} => F.inj f g
  left := F.left
  right := F.right
  row := by
    intro e hem
    obtain ⟨he, bit⟩ := List.mem_filter.mp hem
    obtain ⟨f, g, hf, hg, ne, fa, gb, diff, fl, fr, gl, gr⟩ := F.row e he
    exact ⟨f, g, ⟨hf, hg, ne, F.left e, F.right e, diff, fl, fr, gl, gr,
      ⟨e, he, bit, .inl ⟨rfl,rfl⟩⟩⟩, fa, gb⟩
  label := by
    rintro f g x y hf hg diff ne fx fy gx gy ⟨j, hj, bit, phys⟩
    obtain ⟨e, he, ep, eq⟩ := F.label f g x y hf hg diff ne fx fy gx gy
    have same := F.same he hj ep phys
    subst j
    exact ⟨e, List.mem_filter.mpr ⟨he, bit⟩, ep, eq⟩

theorem cut_iff (h : List Bool) (x y : Nat) :
    Root.Cut corner T (F.kept h) x y ↔
      ∃ e ∈ es, h.getD e false = false ∧ Pair (F.left e) (F.right e) x y := by
  constructor
  · rintro ⟨⟨xy, f, g, hf, hg, ne, fx, fy, gx, gy⟩, lost⟩
    obtain ⟨e, he, p, _⟩ := F.label f g x y hf hg ne xy fx fy gx gy
    refine ⟨e, he, ?_, p⟩
    cases bit : h.getD e false with
    | false => rfl
    | true => exact (lost ⟨e, he, bit, p⟩).elim
  · rintro ⟨e, he, bit, p⟩
    constructor
    · obtain ⟨f, g, hf, hg, ne, _, _, diff, fl, fr, gl, gr⟩ := F.row e he
      rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨diff, f, g, hf, hg, ne, fl, fr, gl, gr⟩
      · exact ⟨Ne.symm diff, f, g, hf, hg, ne, fr, fl, gr, gl⟩
    · rintro ⟨j, hj, keptBit, jp⟩
      have same := F.same he hj p jp
      subst j
      rw [bit] at keptBit
      contradiction

end Full
end Bridge.Hinge
