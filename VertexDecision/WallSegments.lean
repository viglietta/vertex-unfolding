import VertexDecision.CoreMixed

noncomputable section
namespace VertexDecision.Cap
open Flare Plane
open Flare.Sections (Form)

def Chord (F : V3 → Prop) (x y : V3) := ∃ l : Form,
  l.atPt x = 0 ∧ l.atPt y = 0 ∧ ∀ z, F z → z ≠ x → z ≠ y → 0 < l.atPt z

theorem Chord.symm {S : V3 → Prop} {x y} (u : Chord S x y) : Chord S y x := by
  obtain ⟨l,a,b,h⟩ := u
  exact ⟨l,b,a,fun z k p q => h z k q p⟩

namespace WallLine
variable {P : Type} {special : P} {j : Option P} {a b : V2} {α h r x y : ℝ}

def live (special : P) (j : Option P) (α h t : ℝ) :=
  ∃ c p i, Outline.host special c p = j ∧ tick c i α h = t

def contour (special : P) (j : Option P) (a b : V2) (α h r : ℝ) (z : V2) :=
  z=a ∨ z=b ∨ z=(0,0) ∨ z=(1,0) ∨ ∃ t, live special j α h t ∧ z=bend h r t

def spanEdge (special : P) (j : Option P) (a b : V2) (α h r : ℝ) (p q : V2) :=
  ∀ z, contour special j a b α h r z → z ≠ p → z ≠ q → 0 < Cell.turn p q z

theorem live.cut (s : Small α h r) (p : live special j α h x) : Cut α h x := by
  obtain ⟨c,p,i,_,rfl⟩ := p
  exact s.shifts c i

namespace Chain
variable (g : Chain a b α h r) (s : Small α h r)
include g s

theorem base (n : a ≠ b) : spanEdge special j a b α h r b a := by
  obtain ⟨u,v,l⟩ := g.lower n
  rintro _ (rfl|rfl|rfl|rfl|⟨t,k,rfl⟩) p q
  · exact (q rfl).elim
  · exact (p rfl).elim
  · exact u
  · exact v
  · exact l _ (k.cut s)

theorem start : spanEdge special j a b α h r a (0,0) := by
  rintro _ (rfl|rfl|rfl|rfl|⟨t,k,rfl⟩) p q
  · exact (p rfl).elim
  · rw [Cell.rotate,Cell.rotate]
    exact (g.lower p.symm).1
  · exact (q rfl).elim
  · rw [Cell.rotate]
    simpa [Cell.turn,det] using (g.upper _ (.inl rfl)).1
  · rw [Cell.rotate]
    exact ((g.upper _ (.inl rfl)).2 t (k.cut s)).1

theorem finish : spanEdge special j a b α h r (1,0) b := by
  rintro _ (rfl|rfl|rfl|rfl|⟨t,k,rfl⟩) p q
  · rw [Cell.rotate]
    exact (g.lower q).2.1
  · exact (q rfl).elim
  · rw [Cell.rotate,Cell.rotate]
    simpa [Cell.turn,det] using (g.upper _ (.inr rfl)).1
  · exact (p rfl).elim
  · rw [Cell.rotate,Cell.rotate]
    exact ((g.upper _ (.inr rfl)).2 t (k.cut s)).2.1

theorem enter (v : Cut α h x) (first : ∀ t, live special j α h t → x ≤ t) :
    spanEdge special j a b α h r (0,0) (bend h r x) := by
  rintro _ (rfl|rfl|rfl|rfl|⟨t,k,rfl⟩) p q
  · exact ((g.upper _ (.inl rfl)).2 x v).1
  · exact ((g.upper _ (.inr rfl)).2 x v).1
  · exact (p rfl).elim
  · exact (g.contacts _ v).1
  have lt := (first t k).lt_of_ne (fun e => q (by rw [e]))
  exact ((g.contacts _ v).2 _ (k.cut s) lt).1

theorem exit (v : Cut α h x) (last : ∀ t, live special j α h t → t ≤ x) :
    spanEdge special j a b α h r (bend h r x) (1,0) := by
  rintro _ (rfl|rfl|rfl|rfl|⟨t,k,rfl⟩) p q
  · exact ((g.upper _ (.inl rfl)).2 x v).2.1
  · exact ((g.upper _ (.inr rfl)).2 x v).2.1
  · rw [Cell.rotate,Cell.rotate]
    exact (g.contacts _ v).1
  · exact (q rfl).elim
  have lt := (last t k).lt_of_ne (fun e => p (by rw [e]))
  rw [Cell.rotate,Cell.rotate]
  exact ((g.contacts _ (k.cut s)).2 _ v lt).2.1

theorem step (v : Cut α h x) (w : Cut α h y) (lt : x < y)
    (gap : ∀ t, live special j α h t → t ≤ x ∨ y ≤ t) :
    spanEdge special j a b α h r (bend h r x) (bend h r y) := by
  rintro _ (rfl|rfl|rfl|rfl|⟨t,k,rfl⟩) p q
  · exact ((g.upper _ (.inl rfl)).2 x v).2.2 y w lt
  · exact ((g.upper _ (.inr rfl)).2 x v).2.2 y w lt
  · rw [Cell.rotate,Cell.rotate]
    exact ((g.contacts _ v).2 _ w lt).1
  · exact ((g.contacts _ v).2 _ w lt).2.1
  rcases gap t k with h|h
  · rw [Cell.rotate,Cell.rotate]
    exact ((g.contacts _ (k.cut s)).2 _ v (h.lt_of_ne (fun e => p (by rw [e])))).2.2 _ w lt
  · exact ((g.contacts _ v).2 _ w lt).2.2 _ (k.cut s) (h.lt_of_ne (fun e => q (by rw [e])))

theorem first (c : Bool) (p : P) (e : ¬(c = true ∧ p ≠ special)) :
    spanEdge special (Outline.host special c p) a b α h r (0,0) (slotPoint c false α h r) := by
  apply g.enter s (s.shifts _ _)
  rintro _ ⟨f,q,i,h,rfl⟩
  have m : c = true → f = true := by
    intro t
    subst c
    have eq : p = special := by tauto
    simp only [Outline.host,eq,and_self,ite_true] at h
    split at h <;> simp_all
  have l := s.ordered false
  have k := s.ordered true
  have n := s.middle
  cases c <;> cases f <;> cases i <;> first | exact le_rfl | exact l.le | exact k.le | exact (l.trans n).le | exact (l.trans (n.trans k)).le | exact (by cases m rfl)

theorem last (j : Option P) :
    spanEdge special j a b α h r (slotPoint (Outline.last special j).1 true α h r) (1,0) := by
  apply g.exit s (s.shifts _ _)
  rintro _ ⟨f,q,i,h,rfl⟩
  subst j
  have m : f = true → (Outline.last special (Outline.host special f q)).1 = true := by
    intro t; subst f
    by_cases n : q = special <;> simp [Outline.host,Outline.last,n]
  generalize (Outline.last special (Outline.host special f q)).1 = c at *
  have l := s.ordered false
  have k := s.ordered true
  have n := s.middle
  cases f <;> cases c <;> cases i <;> first | exact le_rfl | exact l.le | exact k.le | exact (n.trans k).le | exact (l.trans (n.trans k)).le | exact (by cases m rfl)

theorem gap (c : Bool) : spanEdge special j a b α h r
    (slotPoint c false α h r) (slotPoint c true α h r) := by
  apply g.step s (s.shifts _ _) (s.shifts _ _) (s.ordered c)
  rintro _ ⟨f,p,i,_,rfl⟩
  have l := s.ordered false
  have k := s.ordered true
  have n := s.middle
  cases f <;> cases c <;> cases i <;>
    first | exact .inl le_rfl | exact .inr le_rfl | exact .inl n.le | exact .inr n.le |
      exact .inl (l.trans n).le | exact .inr (n.trans k).le

theorem bridge : spanEdge special j a b α h r
    (slotPoint false true α h r) (slotPoint true false α h r) := by
  apply g.step s (s.shifts _ _) (s.shifts _ _) s.middle
  rintro _ ⟨f,p,i,_,rfl⟩
  cases f <;> cases i <;>
    first | exact .inl le_rfl | exact .inr le_rfl | exact .inl (s.ordered false).le |
      exact .inr (s.ordered true).le

end Chain
end WallLine
end VertexDecision.Cap
