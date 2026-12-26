import VertexDecision.OrderIntervals
import VertexDecision.StrictTree

noncomputable section
namespace VertexDecision.PlaneBranches
open Flare SectorOrder StrictTree

variable {X P : Type} {p : X → P} {r : X → ℝ} {G : X → X → Prop}

def NoCrossing (p : X → P) (r : X → ℝ) (G : X → X → Prop) : Prop :=
  ∀ a b c d, p a = p b → r a < r b → r b < r c → r c < r d →
    G a c → G b d → G a b

structure Certificate (p : X → P) (r : X → ℝ) (G : X → X → Prop)
    (l u : X → ℝ) : Prop where
  contains : ∀ x, l x ≤ r x ∧ r x ≤ u x
  codes : ∀ x y, p x = p y → (G x y ↔ l x = l y)
  same : ∀ x y, p x = p y → l x = l y → u x = u y
  nested : ∀ x y, p x = p y → l x ≠ l y → l x ≤ r y → r y ≤ u x →
    l x < l y ∧ u y < u x

theorem noCrossing_iff [Fintype X] (e : Equivalence G)
    (located : ∀ x y, G x y → p x = p y)
    (distinct : ∀ x y, p x = p y → r x = r y → x = y) :
    NoCrossing p r G ↔ ∃ l u, Certificate p r G l u := by
  classical
  constructor
  · intro good
    have atPoint (z : P) :
        ∃ l u, IntervalTest (fun x : {i // p i = z} => r x.val) l u ∧
        ∀ x y, G x.val y.val ↔ l x = l y := by
      let t := fun x : {i // p i = z} => r x.val
      let H := fun x y : {i // p i = z} => G x.val y.val
      have he : Equivalence H := ⟨fun _ => e.refl _,fun h => e.symm h,fun h k => e.trans h k⟩
      have inj : Function.Injective t := fun x y h =>
        Subtype.ext (distinct x y (x.property.trans y.property.symm) h)
      have nc : Nonalternating t H := fun a b c d =>
        good a b c d (a.property.trans b.property.symm)
      exact nc.intervals he inj
    choose l u test key using atPoint
    have lift (v : ∀ z : P, {i // p i = z} → ℝ) (x : X) (z : P) (h : p x = z) :
        v (p x) ⟨x,rfl⟩ = v z ⟨x,h⟩ := by subst z; rfl
    refine ⟨fun x => l (p x) ⟨x,rfl⟩,fun x => u (p x) ⟨x,rfl⟩,
      fun x => (test (p x)).contains ⟨x,rfl⟩,?_,?_,?_⟩
    · intro x y h
      simpa only [lift l x _ h] using key (p y) ⟨x,h⟩ ⟨y,rfl⟩
    · intro x y h
      simpa only [lift l x _ h, lift u x _ h] using (test (p y)).same ⟨x,h⟩ ⟨y,rfl⟩
    · intro x y h
      simpa only [lift l x _ h, lift u x _ h] using (test (p y)).nested ⟨x,h⟩ ⟨y,rfl⟩
  · rintro ⟨l,u,t⟩ a b c d ab h i j ac bd
    have ca := (located a c ac).symm
    have db := (located b d bd).symm
    have la := (t.codes a c ca.symm).mp ac
    have lb := (t.codes b d db.symm).mp bd
    apply (t.codes a b ab).mpr
    by_contra ne
    have ba := t.nested a b ab ne ((t.contains a).1.trans h.le)
      (i.le.trans ((t.contains c).2.trans_eq (t.same a c ca.symm la).symm))
    have cb := t.nested b c (ab.symm.trans ca.symm) (fun w => ne (la.trans w.symm))
      ((t.contains b).1.trans i.le) (j.le.trans ((t.contains d).2.trans_eq (t.same b d db.symm lb).symm))
    exact (ba.1.trans cb.1).ne la

variable {F V : Type} {T : StrictTree.Tree F}

theorem tree_triangle {a b c : F} (ab : T.adj a b) (bc : T.adj b c) (ca : T.adj c a) :
    a = b ∨ b = c ∨ c = a := by
  rcases ab with ⟨i,u⟩|⟨i,u⟩ <;> rcases bc with ⟨j,v⟩|⟨j,v⟩ <;>
    rcases ca with ⟨k,w⟩|⟨k,w⟩
  · have l := T.down a i
    have m := T.down b j
    have n := T.down c k
    rw [u] at l
    rw [v] at m
    rw [w] at n
    exact False.elim ((l.trans (n.trans m)).false)
  · exact .inr (.inl (u.symm.trans w))
  · exact .inl (w.symm.trans v)
  · exact .inr (.inl (u.symm.trans w))
  · exact .inr (.inr (v.symm.trans u))
  · exact .inr (.inr (v.symm.trans u))
  · exact .inl (w.symm.trans v)
  · have l := T.down b i
    have m := T.down c j
    have n := T.down a k
    rw [u] at l
    rw [v] at m
    rw [w] at n
    exact False.elim ((l.trans (m.trans n)).false)

theorem at_most_two {uses : F → V → Prop} {z : F → V → V2} (h : Exact uses z T)
    {a b c : F} {q : V2}
    (ha : q ∈ convexHull ℝ (corners uses z a))
    (hb : q ∈ convexHull ℝ (corners uses z b))
    (hc : q ∈ convexHull ℝ (corners uses z c)) :
    a = b ∨ b = c ∨ c = a := by
  have edge {i j : F} (ne : i ≠ j) (hi : q ∈ convexHull ℝ (corners uses z i))
      (hj : q ∈ convexHull ℝ (corners uses z j)) : T.adj i j := by
    by_contra miss
    exact Set.disjoint_left.mp ((h i j ne).2 miss) hi hj
  by_contra! bad
  exact (tree_triangle (edge bad.1 ha hb) (edge bad.2.1 hb hc)
    (edge bad.2.2 hc ha)).elim bad.1 (fun k => k.elim bad.2.1 bad.2.2)

theorem exact_noCrossing {uses : F → V → Prop} {z : F → V → V2} (h : Exact uses z T)
    (face : X → F) (point : X → V2)
    (inside : ∀ x, point x ∈ convexHull ℝ (corners uses z (face x)))
    (unique : ∀ x y, point x = point y → face x = face y → x = y)
    (located : ∀ x y, G x y → point x = point y) : NoCrossing point r G := by
  intro a b c d ab i j _ ac _
  have eq := located a c ac
  have three := at_most_two h (inside a) (ab.symm ▸ inside b : point a ∈
    convexHull ℝ (corners uses z (face b))) (eq.symm ▸ inside c : point a ∈
    convexHull ℝ (corners uses z (face c)))
  exfalso
  rcases three with u|u|u
  · exact i.ne (congrArg r (unique a b ab u))
  · exact j.ne (congrArg r (unique b c (ab.symm.trans eq) u))
  · exact (i.trans j).ne (congrArg r (unique c a eq.symm u).symm)

end VertexDecision.PlaneBranches
