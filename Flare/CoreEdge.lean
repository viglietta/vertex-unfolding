import Flare.Separation
import Flare.Intersection
import Flare.Links

noncomputable section
namespace Flare.Stack.Body
open Sections

variable {n : ℕ} (m : Body n)

private theorem two_tips {o : Order n} {f : Facet n} {v : Vertex n} {x y z : Corner}
    (hx : holds o f v x) (hy : holds o f v y) (hz : holds o f v z)
    (xy : x ≠ y) : z = x ∨ z = y := by
  obtain ⟨i,rfl⟩ := (inc_iff _ _).mp hx.2.1
  have aux : ∀ i a b c : Fin 3, i ≠ a → i ≠ b → i ≠ c → a ≠ b → c = a ∨ c = b := by
    decide
  have inj {a b} (ha : rim a) (hb : rim b) (e : o v (index a) = o v (index b)) : a = b :=
    (tip_index a ha).symm.trans ((congrArg tip ((o v).injective e)).trans (tip_index b hb))
  have h := aux i _ _ _ ((inc_neighbor _ _ _).mp hx.2.2) ((inc_neighbor _ _ _).mp hy.2.2)
    ((inc_neighbor _ _ _).mp hz.2.2) (fun e => xy (inj hx.1 hy.1 e))
  exact h.imp (inj hz.1 hx.1) (inj hz.1 hy.1)

private theorem cut_form (v : Vertex n) :
    ∃ l : Form, ∀ w : Vertex n, ∀ x, rim x →
      l.atPt (m.pointAt (w,x)) = m.b.height - dot3 (axis v) (m.b.pt w (index x)) := by
  obtain ⟨l,h⟩ := (stretch_transports m.ht.ne') (Form.ofDot (-(axis v)) m.b.height)
  refine ⟨l,?_⟩
  intro w x hx
  change l.atPt (stretch m.t (m.pos w x)) = _
  rw [h,Form.eval_dot,m.at_rim _ hx]
  simp [dot3]
  ring

private theorem used {f : Sheet n} {x : Slot n} :
    m.face f (m.pointAt x) ↔ Uses m.b.o f x := by
  rw [m.encoded]
  constructor
  · rintro ⟨y,h,e⟩
    exact m.injective e ▸ h
  · exact fun h => ⟨_,h,rfl⟩

theorem core_edge (f : Facet n) (a b : Slot n) (adj : Adjoins m.b.o a b)
    (ha : Uses m.b.o (.inl f) a) (hb : Uses m.b.o (.inl f) b) :
    ∃ l : Form, l.atPt (m.pointAt a) = 0 ∧ l.atPt (m.pointAt b) = 0 ∧
      ∀ c, Uses m.b.o (.inl f) c → c ≠ a → c ≠ b → 0 < l.atPt (m.pointAt c) := by
  have diff : a ≠ b := fun e => adjoins_irrefl _ _ (e ▸ adj)
  obtain ⟨g,h,ne,hh⟩ := edge_two m.b.o a b adj
  have other : ∃ k : Sheet n, Sum.inl f ≠ k ∧ Uses m.b.o k a ∧ Uses m.b.o k b := by
    rcases (hh _).mp ⟨ha,hb⟩ with e | e
    · exact ⟨h,e ▸ ne,(hh h).mpr (.inr rfl)⟩
    · exact ⟨g,e ▸ ne.symm,(hh g).mpr (.inl rfl)⟩
  obtain ⟨k,neq,ka,kb⟩ := other
  rcases k with j|⟨v,s⟩
  · obtain ⟨l,hzero,htest,_⟩ := m.wall_test j
    refine ⟨l,hzero _ ((m.used).mpr ka),hzero _ ((m.used).mpr kb),?_⟩
    intro c hc ca cb
    obtain ⟨le,eq⟩ := htest f _ ((m.used).mpr hc)
    exact lt_of_le_of_ne le (fun e =>
      (common_limit _ _ _ _ _ _ neq diff ha hb ka kb hc ((m.used).mp (eq e.symm))).elim ca cb)
  · obtain ⟨u,x⟩ := a
    obtain ⟨w,y⟩ := b
    obtain ⟨rfl,_⟩ := ka
    obtain ⟨rfl,_⟩ := kb
    obtain ⟨l,test⟩ := m.cut_form v
    refine ⟨l,?_,?_,?_⟩
    · rw [test _ _ ha.1,m.b.level,sub_self]
    · rw [test _ _ hb.1,m.b.level,sub_self]
    rintro ⟨w,z⟩ hc ca cb
    rw [test _ _ hc.1]
    by_cases e : v = w
    · subst w
      have xy : x ≠ y := fun p => diff (Prod.ext rfl p)
      rcases two_tips ha hb hc xy with rfl | rfl
      · exact (ca rfl).elim
      · exact (cb rfl).elim
    exact sub_pos.mpr (m.b.off e _)

end Flare.Stack.Body
