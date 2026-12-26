import VertexDecision.Cap

noncomputable section
namespace VertexDecision.Cap
open Relation
open scoped Classical

abbrev Cyclic {A : Type} (p : A → A) (x y : A) :=
  ReflTransGen (fun a b => p a = b) x y

structure Plates (U K B R : Type) where
  graph : Links U K
  tree : graph.Tree
  owner : R → U
  point : R → B
  unique : ∀ x y, owner x = owner y → point x = point y → x = y
  along : R ≃ R
  stays : ∀ x, owner (along x) = owner x
  long : ∀ x, along (along x) ≠ x
  cycle : ∀ x y, owner x = owner y → Cyclic along x y
  left : K → R
  right : K → R
  first : ∀ k, owner (left k) = graph.left k
  second : ∀ k, owner (right k) = graph.right k
  joint : ∀ k, point (left k) = point (right k)
  distinct : Function.Injective (point ∘ left)
  meeting : ∀ x y, owner x ≠ owner y → point x = point y →
    ∃ k, (x = left k ∧ y = right k) ∨ (x = right k ∧ y = left k)
  root : R
  free : ∀ x, point x = point root → x = root

namespace Plates
variable {U K B R : Type} (A : Plates U K B R)

def uses (u : U) (b : B) := ∃ x, A.owner x = u ∧ A.point x = b

theorem seen (x : R) : A.uses (A.owner x) (A.point x) := ⟨x,rfl,rfl⟩

theorem next_ne (x : R) : A.along x ≠ x := fun e => A.long x ((congrArg _ e).trans e)

theorem side_ne (x : R) : A.point (A.along x) ≠ A.point x :=
  fun e => A.next_ne x (A.unique _ _ (A.stays x) e)

theorem ends_ne (k : K) : A.graph.left k ≠ A.graph.right k := by
  intro eq
  apply A.tree.2 k
  rw [eq]

theorem different (k : K) : A.left k ≠ A.right k :=
  fun e => A.ends_ne k ((A.first k).symm.trans ((congrArg A.owner e).trans (A.second k)))

theorem pair {x y : R} (ne : x ≠ y) (h : A.point x = A.point y) :
    ∃ k, (x = A.left k ∧ y = A.right k) ∨ (x = A.right k ∧ y = A.left k) :=
  A.meeting x y (fun e => ne (A.unique x y e h)) h

theorem one_other {x y z : R} (ne : x ≠ y) (nf : x ≠ z)
    (h : A.point x = A.point y) (g : A.point x = A.point z) : y = z := by
  obtain ⟨i,u⟩ := A.pair ne h
  obtain ⟨j,v⟩ := A.pair nf g
  have pi : A.point (A.left i) = A.point x := by
    rcases u with ⟨e,_⟩|⟨e,_⟩ <;> rw [e]
    exact A.joint i
  have pj : A.point (A.left j) = A.point x := by
    rcases v with ⟨e,_⟩|⟨e,_⟩ <;> rw [e]
    exact A.joint j
  obtain rfl := A.distinct (pi.trans pj.symm)
  have := A.different i
  grind

def swap (x : R) : R :=
  if h : ∃ y, x ≠ y ∧ A.point x = A.point y then Classical.choose h else x

theorem flip {x y : R} (ne : x ≠ y) (h : A.point x = A.point y) : A.swap x = y := by
  have p : ∃ z, x ≠ z ∧ A.point x = A.point z := ⟨y,ne,h⟩
  rw [swap,dite_eq_left p]
  exact A.one_other (Classical.choose_spec p).1 ne (Classical.choose_spec p).2 h

theorem swap_point (x : R) : A.point (A.swap x) = A.point x := by
  rw [swap]
  split
  · rename_i h
    exact (Classical.choose_spec h).2.symm
  · rfl

theorem involution : Function.Involutive A.swap := by
  intro x
  by_cases e : A.swap x = x
  · rw [e,e]
  · exact A.flip e (A.swap_point x)

def hop : R ≃ R := A.along.trans (Equiv.mk A.swap A.swap A.involution A.involution)

theorem hop_point (x : R) : A.point (A.hop x) = A.point (A.along x) := A.swap_point _

theorem proper (u v : U) (a b : B) (ne : u ≠ v)
    (p : A.uses u a) (q : A.uses v a) (s : A.uses u b) (t : A.uses v b) : a = b := by
  obtain ⟨x,rfl,rfl⟩ := p
  obtain ⟨y,rfl,ey⟩ := q
  obtain ⟨z,ez,rfl⟩ := s
  obtain ⟨w,ew,ep⟩ := t
  obtain ⟨i,hi⟩ := A.meeting x y ne ey.symm
  obtain ⟨j,hj⟩ := A.meeting z w (by rwa [ez,ew]) ep.symm
  have eq : i = j := by
    by_contra diff
    apply A.tree.2 i
    have hx : A.owner x = A.graph.left i ∧ A.owner y = A.graph.right i ∨
        A.owner x = A.graph.right i ∧ A.owner y = A.graph.left i := by
      rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl ⟨A.first i,A.second i⟩
      · exact .inr ⟨A.second i,A.first i⟩
    have hz : A.owner z = A.graph.left j ∧ A.owner w = A.graph.right j ∨
        A.owner z = A.graph.right j ∧ A.owner w = A.graph.left j := by
      rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl ⟨A.first j,A.second j⟩
      · exact .inr ⟨A.second j,A.first j⟩
    refine ReflTransGen.single ⟨⟨j,Ne.symm diff⟩,?_⟩
    change (A.graph.left j = A.graph.left i ∧ A.graph.right j = A.graph.right i) ∨
      (A.graph.left j = A.graph.right i ∧ A.graph.right j = A.graph.left i)
    grind
  subst j
  have := A.joint i
  grind

theorem cross {i : K} {x y : R} (e : A.hop x = y)
    (diff : ¬ReflTransGen (A.graph.erase i).Adj (A.owner x) (A.owner y)) :
    (A.along x = A.left i ∧ y = A.right i) ∨
      (A.along x = A.right i ∧ y = A.left i) := by
  have own : A.owner (A.along x) ≠ A.owner y := by
    intro h
    rw [A.stays] at h
    exact diff (h ▸ ReflTransGen.refl)
  obtain ⟨j,order⟩ := A.meeting (A.along x) y own (e ▸ (A.hop_point x).symm)
  by_cases eq : j = i
  · exact eq ▸ order
  apply False.elim
  apply diff
  refine ReflTransGen.single ⟨⟨j,eq⟩,?_⟩
  rw [← A.stays x]
  change (A.graph.left j = A.owner (A.along x) ∧ A.graph.right j = A.owner y) ∨
    (A.graph.left j = A.owner y ∧ A.graph.right j = A.owner (A.along x))
  rw [← A.first,← A.second]
  grind

variable [Fintype R]

theorem closed_back (p : R → Prop) (step : ∀ x, p x → p (A.hop x))
    (x : R) (h : p (A.hop x)) : p x := by
  let advance : {y // p y} → {y // p y} := fun z => ⟨A.hop z.val,step _ z.property⟩
  have inj : Function.Injective advance := fun u v e =>
    Subtype.ext (A.hop.injective (congrArg Subtype.val e))
  obtain ⟨u,e⟩ := (Finite.surjective_of_injective inj) ⟨A.hop x,h⟩
  have eq : u.val = x := A.hop.injective (congrArg Subtype.val e)
  exact eq ▸ u.property

theorem across_joint (p : R → Prop) (step : ∀ x, p x → p (A.hop x)) (i : K) :
    p (A.left i) ↔ p (A.right i) := by
  let same := ReflTransGen (A.graph.erase i).Adj
  have no : ¬same (A.graph.left i) (A.graph.right i) := A.tree.2 i
  have never (a b : R) (x : U) (start : A.owner a = x) (split : ¬same x (A.owner b))
      (ne : a ≠ b) (joint : A.point a = A.point b)
      (cut : ∀ u v, A.hop u = v → ¬same (A.owner u) (A.owner v) →
         (A.along u = a ∧ v = b) ∨ (A.along u = b ∧ v = a)) : p a → p b := by
    intro pa
    by_contra miss
    let Q (y : R) := p y ∧ same x (A.owner y)
    have stable (y : R) (hy : Q y) : Q (A.hop y) := by
      have done := step _ hy.1
      refine ⟨done,?_⟩
      by_cases local' : same (A.owner y) (A.owner (A.hop y))
      · exact ReflTransGen.trans hy.2 local'
      rcases cut y _ rfl local' with ⟨_,eq⟩|⟨out,_⟩
      · exact (miss (eq ▸ done)).elim
      · have eq := (A.stays y).symm.trans (congrArg A.owner out)
        exact (split (eq ▸ hy.2)).elim
    let y := A.along.symm b
    have hop : A.hop y = a := by
      change A.swap (A.along (A.along.symm b)) = a
      rw [Equiv.apply_symm_apply,A.flip (Ne.symm ne) joint.symm]
    have stay : Q y := A.closed_back Q stable y (by rw [hop]; exact ⟨pa,by rw [start]⟩)
    have endAt : A.owner y = A.owner b := by
      rw [← A.stays y]
      exact congrArg _ (A.along.apply_symm_apply b)
    exact split (endAt ▸ stay.2)
  constructor
  · apply never (A.left i) (A.right i) _ (A.first i) _ (A.different i) (A.joint i)
    · exact fun _ _ e => A.cross e
    · rw [A.second]
      exact no
  · apply never (A.right i) (A.left i) _ (A.second i) _ (A.different i).symm (A.joint i).symm
    · exact fun _ _ e h => (A.cross e h).symm
    · rw [A.first]
      exact fun h => no ((A.graph.erase i).reverse h)

theorem global (x y : R) : Cyclic A.hop x y := by
  let p := Cyclic A.hop x
  have step (u : R) (h : p u) : p (A.hop u) := ReflTransGen.tail h rfl
  have next (u : R) (h : p u) : p (A.along u) := by
    have done := step u h
    by_cases e : A.hop u = A.along u
    · exact e ▸ done
    obtain ⟨i,eq⟩ := A.pair e (A.hop_point u)
    rcases eq with ⟨a,b⟩|⟨a,b⟩ <;> rw [a] at done <;> rw [b]
    · exact (A.across_joint p step i).mp done
    · exact (A.across_joint p step i).mpr done
  have same (a b : R) (h : A.owner a = A.owner b) (s : p a) : p b := by
    have path := A.cycle a b h
    clear h
    induction path with
    | refl => exact s
    | tail _ e ih => exact e ▸ next _ ih
  have reach (v : U) (path : ReflTransGen A.graph.Adj (A.owner x) v) :
      ∃ a, A.owner a = v ∧ p a := by
    induction path with
    | refl => exact ⟨x,rfl,.refl⟩
    | tail _ edge ih =>
      obtain ⟨a,e,h⟩ := ih
      obtain ⟨i,⟨l,r⟩|⟨l,r⟩⟩ := edge
      · exact ⟨_,(A.second i).trans r,(A.across_joint p step i).mp
          (same _ _ (e.trans ((A.first i).trans l).symm) h)⟩
      · exact ⟨_,(A.first i).trans l,(A.across_joint p step i).mpr
          (same _ _ (e.trans ((A.second i).trans r).symm) h)⟩
  obtain ⟨a,e,h⟩ := reach _ (A.tree.1 _ (A.owner y))
  exact same _ _ e h

omit [Fintype R] in
theorem next_use (x : R) : A.uses (A.owner x) (A.point (A.along x)) :=
  ⟨_,A.stays x,rfl⟩

omit [Fintype R] in
theorem support_side (x : R) :
    ∃! u, A.uses u (A.point x) ∧ A.uses u (A.point (A.along x)) := by
  refine ⟨A.owner x,⟨A.seen x,A.next_use x⟩,?_⟩
  intro u h
  by_contra ne
  exact A.side_ne x (A.proper _ _ _ _ ne h.2 (A.next_use x) h.1 (A.seen x))

omit [Fintype R] in
theorem same_side (x y : R)
    (s : A.point x = A.point y ∧ A.point (A.along x) = A.point (A.along y) ∨
         A.point x = A.point (A.along y) ∧ A.point (A.along x) = A.point y) : x = y := by
  have e : A.owner x = A.owner y := by
    apply (A.support_side x).unique ⟨A.seen x,A.next_use x⟩
    rcases s with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    · exact ⟨A.seen y,A.next_use y⟩
    · exact ⟨A.next_use y,A.seen y⟩
  rcases s with ⟨a,_⟩|⟨a,b⟩
  · exact A.unique _ _ e a
  have h := A.unique x (A.along y) (e.trans (A.stays y).symm) a
  have g := A.unique (A.along x) y ((A.stays x).trans e) b
  exact (A.long y ((congrArg A.along h.symm).trans g)).elim

end Plates
end VertexDecision.Cap
