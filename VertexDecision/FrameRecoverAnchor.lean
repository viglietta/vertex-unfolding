import VertexDecision.FrameRecoverCost

namespace VertexDecision.FrameRecover
open Flare Variants Relation

variable {F V : Type} {u : F → V → Prop} {a : V → V → Prop}
    {D E : Direction u a} {d e : Frame F V}

structure Anchored (u : F → V → Prop) (a : V → V → Prop)
    (r : Dart F V) (base : V → F) (d : Frame F V) : Prop where
  start : Good u a r
  choose : ∃ D : Direction u a, Faithful D d ∧ D.forward r.1 r.2.1 r.2.2
  basepoint : ∀ v, u (base v) v ∧ d.around v (base v) = 0

variable [Fintype V] [Fintype F] {s : F → V3 → Prop} {p : V → V3}
    (h : PolyhedralSphere s p u a)
include h

theorem orientations {r : Dart F V} (o : Good u a r)
    (k : D.forward r.1 r.2.1 r.2.2 ↔ E.forward r.1 r.2.1 r.2.2)
    {f : F} {i j : V} (ij : a i j) (fi : u f i) (fj : u f j) :
    D.forward f i j ↔ E.forward f i j := by
  have go (x : Mark F V) (path : ReflTransGen (Step u a) (r,true) x) :
      D.forward x.1.1 x.1.2.1 x.1.2.2 ↔ E.forward x.1.1 x.1.2.1 x.1.2.2 := by
    induction path with
    | refl => exact k
    | tail _ z ih =>
      have t := opposite D z.1 z.2.1 z.2.2.1
      have w := opposite E z.1 z.2.1 z.2.2.1
      tauto
  obtain ⟨_,path⟩ := all_darts h o f i j ij fi fj
  exact go _ path

variable {r : Dart F V} {base : V → F}
    (c : Anchored u a r base d) (g : Anchored u a r base e)
include c g

theorem same_ports {f : F} {i : V} (fi : u f i) : d.nextTo f i = e.nextTo f i := by
  obtain ⟨D,m,q⟩ := c.choose
  obtain ⟨E,n,w⟩ := g.choose
  obtain ⟨ij,fj,fw⟩ := m.ports.out fi
  obtain ⟨ik,fk,bk⟩ := m.ports.incoming fi
  exact Prod.ext (n.ports.only_out fi fj ij
    ((orientations h c.start (D:=D) (E:=E) (iff_of_true q w) ij fi fj).mp fw))
    (n.ports.only_in fi fk ik
      (fun z => bk ((orientations h c.start (D:=D) (E:=E) (iff_of_true q w) ik fi fk).mpr z)))

theorem same_rank (fs : Index F) {f : F} {v : V} (fv : u f v) :
    d.around v f = e.around v f := by
  classical
  obtain ⟨D,m,_⟩ := c.choose
  obtain ⟨E,n,_⟩ := g.choose
  obtain ⟨k,t⟩ := full_orbit m.ports fs h (c.basepoint v).1 fv
  let x := fun i : ℕ => (rotate fs u d.nextTo v)^[i] (base v)
  have go (i : ℕ) : u (x i) v ∧ d.around v (x i) = e.around v (x i) := by
    induction i with
    | zero => exact ⟨(c.basepoint v).1,(c.basepoint v).2.trans (g.basepoint v).2.symm⟩
    | succ i ih =>
      have t : x (i+1) = rotate fs u d.nextTo v (x i) := Function.iterate_succ_apply' _ _ _
      rw [t]
      obtain ⟨ne,j,k⟩ := across m.ports fs h ih.1
      have q := m.order.advance ne ih.1 j k
      rw [same_ports h c g ih.1] at k
      have w := n.order.advance ne ih.1 j k
      refine ⟨j,?_⟩
      rcases q with z|z
      · have eq := m.order.unique j (c.basepoint v).1 (z.trans (c.basepoint v).2.symm)
        rw [eq,(c.basepoint v).2,(g.basepoint v).2]
      rcases w with y|y
      · have eq := n.order.unique j (g.basepoint v).1 (y.trans (g.basepoint v).2.symm)
        rw [eq,(c.basepoint v).2,(g.basepoint v).2]
      rw [z,y,ih.2]
  rw [← t]
  exact (go k).2

omit c g h in
theorem anchored (fs : Index F) (vs : Index V) (u : F → V → Prop) (a : V → V → Prop)
    [∀ f i, Decidable (u f i)] [DecidableRel a] [DecidableEq F] [DecidableEq V]
    (h : PolyhedralSphere s p u a) :
    Anchored u a (start fs vs u a) (fun v => fs.pick (fun f => u f v)) (make fs vs u a) := by
  obtain ⟨D,w⟩ := signs_correct fs vs u a h
  have m := ports_correct vs u a _ D w h.twoSides
  have k := start_good fs vs u a h
  refine ⟨k,⟨D,assembled m fs h vs,(w _ _ _ k.1 k.2.1 k.2.2).mp ?_⟩,?_⟩
  · exact (finished fs vs u a h _).mpr .refl
  intro v
  have b := fs.picked (fun f => u f v) (h.surface v)
  exact ⟨b,Nat.eq_zero_of_le_zero
    ((number_spec fs (one_predecessor m fs h v) (full_orbit m fs h b b)).2.2 0 rfl)⟩

end VertexDecision.FrameRecover
