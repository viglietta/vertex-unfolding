import VertexDecision.FrameInvariantShift

namespace VertexDecision.FrameInvariant
open Flare Variants FrameRecover

variable {F V : Type} {u : F → V → Prop} {a : V → V → Prop} {D : Direction u a}
    {d : Frame F V} {m : V → ℕ}

def backward (d : Frame F V) (m : V → ℕ) : Frame F V where
  triple f := ((d.triple f).1,(d.triple f).2.swap)
  nextTo f v := (d.nextTo f v).swap
  around v f := m v - d.around v f

theorem reverse_faithful [Fintype F] [Fintype V] {s : F → V3 → Prop} {p : V → V3}
    (h : PolyhedralSphere s p u a) (fs : FrameRecover.Index F)
    (c : Faithful D d) (t : Maximal u d m) : Faithful D.flip (backward d m) := by
  refine ⟨⟨fun {_ _} fv => c.ports.incoming fv,?_⟩,?_,⟨?_,?_,?_⟩⟩
  · intro f v fv
    obtain ⟨vi,fi,w⟩ := c.ports.out fv
    exact ⟨vi,fi,fun z => z w⟩
  · intro f
    exact ⟨(c.triple f).1,congrArg Prod.swap (c.triple f).2⟩
  · intro v
    obtain ⟨f,fv,w⟩ := t.last v
    exact ⟨f,fv,by simp [backward,w]⟩
  · intro v f g fv gv q
    have l := t.bound fv
    have r := t.bound gv
    apply c.order.unique fv gv
    simp only [backward] at q
    omega
  intro v f g ne fv gv gi
  change u g (d.nextTo f v).1 at gi
  obtain ⟨vi,fi,w⟩ := c.ports.out fv
  have eq := c.ports.only_in gv gi vi ((D.opposite ne vi fv fi gv gi).mp w)
  have fk : u f (d.nextTo g v).2 := eq ▸ fi
  have q := consecutive h fs c t ne.symm gv fv fk
  have l := t.bound fv
  simp only [backward]
  omega

variable {z : F → V → V2} {j : V → F → F → Prop}

theorem reverse_surface (t : Maximal u d m) (s : OnSurface d j) (q : Groups u z j) :
    OnSurface (backward d m) j := by
  intro v i k l r ik kl lr il kr
  obtain ⟨iv,lv,_⟩ := q.matchAt _ _ _ il
  obtain ⟨kv,rv,_⟩ := q.matchAt _ _ _ kr
  have rk := q.symmetric _ _ _ kr
  have li := q.symmetric _ _ _ il
  have bi := t.bound iv
  have bk := t.bound kv
  have bl := t.bound lv
  have br := t.bound rv
  simp only [backward] at ik kl lr
  have rl := s v r l k i (by omega) (by omega) (by omega) rk li
  exact q.transitive _ _ _ _ il (q.transitive _ _ _ _ (q.symmetric _ _ _ rl) rk)

end VertexDecision.FrameInvariant
