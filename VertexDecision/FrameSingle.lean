import VertexDecision.FrameInvariant

namespace VertexDecision.FrameInvariant
open Flare Variants FrameRecover
variable {F V : Type} {u : F → V → Prop} {a : V → V → Prop} {D : Direction u a}
    {d : Frame F V} [Fintype F] [Fintype V] {s : F → V3 → Prop} {p : V → V3}
    (h : PolyhedralSphere s p u a) (c : Faithful D d)

def Single (u : F → V → Prop) (v : V) (f g : F) :=
  ∀ w, u f w → u g w → v = w

include h c in
theorem separated_pair {v : V} {f g q : F} {b : ℕ} (fv : u f v) (gv : u g v) (qv : u q v)
    (one : d.around v f < b) (two : b < d.around v g)
    (out : d.around v q < d.around v f ∨ d.around v g < d.around v q) :
    Single u v f g := by
  classical
  intro w fw gw
  by_contra ne
  have dif : f ≠ g := fun z => (one.trans two).ne (congrArg (d.around v) z)
  have vw := (h.shared f g v w dif ne fv fw gv gw).1
  let fs : FrameRecover.Index F := ⟨Finset.univ.toList,f,by simp⟩
  obtain ⟨m,t⟩ := maximal c
  have le := t.bound qv
  by_cases k : D.forward f v w
  · have e := c.ports.only_in gv gw vw ((D.opposite dif vw fv fw gv gw).mp k)
    have z := consecutive h fs c t dif.symm gv fv (e ▸ fw)
    omega
  have e := c.ports.only_in fv fw vw k
  have z := consecutive h fs c t dif fv gv (e ▸ gw)
  omega

def Pairs (u : F → V → Prop) (d : Frame F V) (j : V → F → F → Prop) :=
  ∀ v i l r b, d.around v i < d.around v l → d.around v l < d.around v r →
    d.around v r < d.around v b → Single u v i r → Single u v l b → j v i r → j v l b → j v i l

include h c in
theorem surface_iff_single {j : V → F → F → Prop}
    (inc : ∀ v f g, j v f g → u f v ∧ u g v) :
    OnSurface d j ↔ Pairs u d j := by
  constructor
  · exact fun law v i l r b il lr rb _ _ => law v i l r b il lr rb
  intro law v i l r b il lr rb e f
  obtain ⟨iv,rv⟩ := inc _ _ _ e
  obtain ⟨lv,bv⟩ := inc _ _ _ f
  exact law v i l r b il lr rb (separated_pair h c iv rv bv il lr (.inr rb))
    (separated_pair h c lv bv iv lr rb (.inl il)) e f

end VertexDecision.FrameInvariant
