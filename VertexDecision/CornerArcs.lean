import VertexDecision.Compass

noncomputable section
namespace VertexDecision.Compass
open Flare Plane Cell

structure Arc (a b : V2) : Prop where
  start : sq2 a = 1
  finish : sq2 b = 1
  distinct : a ≠ b

def one (a b : V2) := mid a (mid a b)
def two (a b : V2) := mid a b

variable {a b c d u : V2}
namespace Arc

theorem second (e : Arc a b) :
    sq2 (two a b) = 1 ∧ 0 < turn a (two a b) b ∧
      0 < det a (two a b) ∧ 0 < det (two a b) b :=
  arc e.start e.finish e.distinct

theorem first (e : Arc a b) :
    sq2 (one a b) = 1 ∧ 0 < turn a (one a b) (two a b) ∧
      0 < det a (one a b) ∧ 0 < det (one a b) (two a b) :=
  arc e.start e.second.1 (left_ne e.second.2.1)

theorem front (e : Arc a b) : 0 < turn a (one a b) b ∧ 0 < turn (one a b) (two a b) b :=
  transit e.start e.first.1 e.second.1 e.finish e.first.2.1 e.second.2.1

theorem outer (e : Arc a b) (hu : sq2 u = 1) (p : 0 < turn a b u) :
    0 < turn a (one a b) u ∧ 0 < turn (one a b) (two a b) u ∧
    0 < turn (two a b) b u := by
  obtain ⟨t,w⟩ := transit e.start e.second.1 e.finish hu e.second.2.1 p
  obtain ⟨y,z⟩ := transit e.start e.first.1 e.second.1 hu e.first.2.1 t
  exact ⟨y,z,w⟩

theorem beyond (e : Arc a b) (hu : sq2 u = 1) (hc : sq2 c = 1)
    (s : 0 < turn a b u) (t : 0 < turn a u c) :
    0 < turn u c (one a b) ∧ 0 < turn u c (two a b) := by
  have step {v} (hv : sq2 v = 1) (m : 0 < turn a v b) : 0 < turn u c v := by
    have aux := (transit e.start hv e.finish hu m s).1
    rw [← Cell.rotate]
    exact (transit e.start hv hu hc aux t).2
  exact ⟨step e.first.1 e.front.1,step e.second.1 e.second.2.1⟩

theorem from_base (e : Arc a b) (hu : sq2 u = 1) (p : 0 < turn a b u) :
    0 < turn u a (one a b) ∧ 0 < turn u a (two a b) ∧
    0 < turn b u (one a b) ∧ 0 < turn b u (two a b) := by
  have t := transit e.start e.first.1 e.finish hu e.front.1 p
  have s := transit e.start e.second.1 e.finish hu e.second.2.1 p
  exact ⟨by rw [Cell.rotate]; exact t.1,by rw [Cell.rotate]; exact s.1,
    by rw [← Cell.rotate]; exact t.2,by rw [← Cell.rotate]; exact s.2⟩

theorem backward (e : Arc a b) :
    0 < turn b a (one a b) ∧ 0 < turn b a (two a b) :=
  ⟨by rw [Cell.rotate]; exact e.front.1,by rw [Cell.rotate]; exact e.second.2.1⟩

end Arc

structure Sector (a b c d : V2) : Prop where
  first : Arc a b
  other : Arc c d
  mid1 : 0 < turn a b c
  mid2 : 0 < turn a b d
  mid3 : 0 < turn c d a
  mid4 : 0 < turn c d b

namespace Sector

theorem cycle (h : Sector a b c d) : Sector c d a b :=
  ⟨h.other,h.first,h.mid3,h.mid4,h.mid1,h.mid2⟩

theorem gap (h : Sector a b c d) :
    0 < turn a b (one c d) ∧ 0 < turn a b (two c d) :=
  h.other.beyond h.first.start h.first.finish h.mid3 (by rw [Cell.rotate]; exact h.mid1)

theorem seam (h : Sector a b c d) :
    0 < turn b c a ∧ 0 < turn b c (one a b) ∧ 0 < turn b c (two a b) ∧
    0 < turn b c (one c d) ∧ 0 < turn b c (two c d) ∧ 0 < turn b c d := by
  have l := h.first.from_base h.other.start h.mid1
  have r := h.other.from_base h.first.finish h.mid4
  exact ⟨by rw [← Cell.rotate]; exact h.mid1,l.2.2.1,l.2.2.2,r.1,r.2.1,
    by rw [Cell.rotate]; exact h.mid4⟩

theorem build {n : V2} (ha : sq2 a = 1) (hb : sq2 b = 1)
    (hc : sq2 c = 1) (hd : sq2 d = 1)
    (p : 0 < det d a) (q : 0 < det b c)
    (u : 0 < dot2 n d) (v : 0 < dot2 n a)
    (w : dot2 n b < 0) (z : dot2 n c < 0) :
    Sector a b c d := by
  have u' : dot2 (-n) d < 0 := by simp [dot2] at u ⊢; linarith
  have v' : dot2 (-n) a < 0 := by simp [dot2] at v ⊢; linarith
  have w' : 0 < dot2 (-n) b := by simp [dot2] at w ⊢; linarith
  have z' : 0 < dot2 (-n) c := by simp [dot2] at z ⊢; linarith
  have dab := shield hd ha hb p u v w
  have dac := shield hd ha hc p u v z
  have bca := shield hb hc ha q w' z' v'
  have bcd := shield hb hc hd q w' z' u'
  refine ⟨⟨ha,hb,fun e => by rw [e] at v; exact lt_asymm v w⟩,
    ⟨hc,hd,fun e => by rw [e] at z; exact lt_asymm u z⟩,?_,?_,?_,?_⟩
  · rwa [Cell.rotate]
  · rwa [← Cell.rotate]
  · rwa [Cell.rotate]
  · rwa [← Cell.rotate]

end Sector
end VertexDecision.Compass
