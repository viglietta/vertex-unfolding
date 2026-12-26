import VertexDecision.FrameInvariantMirror

namespace VertexDecision.FrameInvariant
open Flare Variants FrameRecover PolicyPrint

section

variable {F V : Type} [Fintype F] [Fintype V] {u : F → V → Prop} {a : V → V → Prop}
    {d e : Frame F V} {D E : Direction u a} {s : F → V3 → Prop} {p : V → V3}
    (h : PolyhedralSphere s p u a) (c : Faithful D d) (g : Faithful E e)

include h c g

theorem change_frame (policy : Policy) (w : Unfolds policy d p u) : Unfolds policy e p u := by
  classical
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 4) h.size)
  obtain ⟨f,fv⟩ := h.surface v
  let fs : FrameRecover.Index F := ⟨Finset.univ.toList,f,by simp⟩
  let r : Dart F V := (f,v,(e.nextTo f v).1)
  obtain ⟨vi,fi,q⟩ := g.ports.out fv
  have o : Good u a r := ⟨vi,fv,fi⟩
  by_cases b : D.forward f v (e.nextTo f v).1
  · exact shifted h fs c g o b q policy w
  obtain ⟨m,t⟩ := maximal c
  exact shifted h fs (reverse_faithful h fs c t) g o b q policy (reflected_unfolds t w)

theorem invariant (policy : Policy) : Unfolds policy d p u ↔ Unfolds policy e p u :=
  ⟨change_frame h c g policy,change_frame h g c policy⟩

end

def Geometric (t : Table) (policy : Policy) :=
  ∃ (D : Direction t.includes (Rim.byRows t.includes)) (d : InputFrame t),
    Faithful D d ∧ answer t d policy

variable {x : Binary.Word} (v : Binary.valid x)
include v

theorem every_frame (policy : Policy)
    {D : Direction (Binary.surface x).includes (Rim.byRows (Binary.surface x).includes)}
    {d : InputFrame (Binary.surface x)} (c : Faithful D d) :
    Binary.sat (FrameRecover.print x policy) ↔ answer (Binary.surface x) d policy := by
  obtain ⟨e,_,⟨E,g⟩,k⟩ := automatic v
  exact (k policy).2.2.trans (invariant (table_sphere _ (surface_valid v)) g c policy)

theorem reduction (policy : Policy) :
    Binary.parse (FrameRecover.print x policy) = FrameRecover.program x policy ∧
    (FrameRecover.print x policy).length ≤ outputBound x.length ∧
    (Binary.sat (FrameRecover.print x policy) ↔ Geometric (Binary.surface x) policy) := by
  obtain ⟨d,_,⟨D,c⟩,k⟩ := automatic v
  obtain ⟨a,b,q⟩ := k policy
  exact ⟨a,b,fun m => ⟨D,d,c,q.mp m⟩,fun ⟨_,_,g,y⟩ => (every_frame v policy g).mpr y⟩

end VertexDecision.FrameInvariant
