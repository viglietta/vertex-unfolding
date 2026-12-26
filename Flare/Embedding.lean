import Flare.Surface
import Flare.CoreEdge
import Flare.PanelEdge
import Flare.Euler

noncomputable section
namespace Flare.Stack
open Sections Relation

variable {n : ℕ}

theorem links_whole (o : Order n) (x : Slot n) (a b : Sheet n ⊕ Slot n)
    (ha : linkNodes (Uses o) (Adjoins o) x a) (hb : linkNodes (Uses o) (Adjoins o) x b) :
    ReflTransGen (linkEdges (Uses o) (Adjoins o) x) a b := by
  have hv : linkNodes (Uses o) (Adjoins o) x = LinkVertex o x := by
    funext k; cases k <;> rfl
  have he : linkEdges (Uses o) (Adjoins o) x = LinkEdge o x := by
    funext k j; cases k <;> cases j <;> rfl
  rw [hv] at ha hb
  rw [he]
  exact link_connected o x a b ha hb

theorem graph_connected (o : Order n) (a b : Slot n) : ReflTransGen (Adjoins o) a b := by
  have spare : ∀ x y : Corner, ∃ z, x ≠ z ∧ y ≠ z := by decide
  obtain ⟨z,h,k⟩ := spare a.2 b.2
  let c := (a.1,z)
  have ha : a ≠ c := fun e => h (congrArg Prod.snd e)
  have hb : b ≠ c := fun e => k (congrArg Prod.snd e)
  have u := three_connected o a b c c ha ha hb hb
  have lift (i j : Slot n) (k : ReflTransGen (fun x y => Adjoins o x y ∧
      x ≠ c ∧ x ≠ c ∧ y ≠ c ∧ y ≠ c) i j) : ReflTransGen (Adjoins o) i j := by
    induction k with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail e.1
  exact lift a b u

namespace Body
variable (m : Body n)

theorem at_slot (f : Sheet n) (a : Slot n) :
    m.face f (m.pointAt a) ↔ Uses m.b.o f a := by
  rw [m.encoded]
  constructor
  · rintro ⟨b,h,e⟩
    rwa [← m.injective e]
  · exact fun h => ⟨_,h,rfl⟩

theorem planar (f : Sheet n) :
    ∃ l : Form, (∀ p, m.face f p → l.atPt p = 0) ∧ ∃ p, l.atPt p ≠ 0 := by
  rcases f with f|⟨v,g⟩
  · obtain ⟨l,h,_,u,_⟩ := m.wall_test f
    exact ⟨l,h,u⟩
  · obtain ⟨l,h,u,_⟩ := (m.param v).placed_planar (m.frame v) g
    rw [m.panel]
    exact ⟨l,h,u⟩

theorem panel_across (f : Facet n) (v : Vertex n) (g : Panel) (a : Slot n)
    (u : Uses m.b.o (.inl f) a) (w : Uses m.b.o (.inr (v,g)) a) :
    Across (m.face (.inl f)) (m.face (.inr (v,g))) := by
  obtain ⟨l,h,_,_,k⟩ := m.wall_test f
  exact ⟨l,h,k v g _ ((m.at_slot _ _).mpr u) ((m.at_slot _ _).mpr w)⟩

theorem nonflat (f g : Sheet n) (a : Slot n) (ne : f ≠ g)
    (u : Uses m.b.o f a) (w : Uses m.b.o g a) :
    Across (m.face f) (m.face g) ∨ Across (m.face g) (m.face f) := by
  rcases f with f|⟨v,f⟩ <;> rcases g with g|⟨z,g⟩
  · obtain ⟨b,hb,hn⟩ := core_other m.b.o g f (fun e => ne (by rw [e]))
    obtain ⟨l,h,k,_⟩ := m.wall_test f
    have p := (m.at_slot _ _).mpr hb
    exact .inl ⟨l,h,_,p,fun e => hn ((m.at_slot _ _).mp ((k g _ p).2 e))⟩
  · exact .inl (m.panel_across f z g a u w)
  · exact .inr (m.panel_across g v f a w u)
  · have hv : v = z := u.1.trans w.1.symm
    subst z
    obtain ⟨l,h,_,k⟩ := (m.param v).placed_planar (m.frame v) f
    rw [m.panel,m.panel]
    exact .inl ⟨l,h,k g (fun e => ne (by rw [e]))⟩

theorem proper (f g : Sheet n) (p : V3) :
    Hull (m.face f) p ∧ Hull (m.face g) p ↔ Hull (fun q => m.face f q ∧ m.face g q) p := by
  constructor
  · rintro ⟨u,v⟩
    by_cases e : f = g
    · subst g
      exact u.mono fun _ h => ⟨h,h⟩
    rcases m.separated f g e with h|h
    · exact common_hull h (fun _ a b => ⟨a,b⟩) u v
    · exact common_hull h (fun _ a b => ⟨b,a⟩) v u
  · exact fun h => ⟨h.mono (fun _ k => k.1),h.mono (fun _ k => k.2)⟩

theorem convex (f : Sheet n) (a b : Slot n) (adj : Adjoins m.b.o a b)
    (ha : Uses m.b.o f a) (hb : Uses m.b.o f b) :
    ∃ l : Form, l.atPt (m.pointAt a) = 0 ∧ l.atPt (m.pointAt b) = 0 ∧
      ∀ c, Uses m.b.o f c → c ≠ a → c ≠ b → 0 < l.atPt (m.pointAt c) := by
  rcases f with f|⟨v,g⟩
  · exact m.core_edge f a b adj ha hb
  · exact m.panel_edge v g a b adj ha hb

end Body
end Flare.Stack
