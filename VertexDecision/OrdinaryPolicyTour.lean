import VertexDecision.OrdinaryPolicy
import VertexDecision.RimClasses

namespace VertexDecision.OrdinaryPolicy
open Flare FrameRecover FrameInvariant Variants

variable {F V : Type} {u : F → V → Prop} {d : Frame F V} {a : V → V → Prop}
    {D : Direction u a} (c : Faithful D d)

include c

theorem incoming_unique {f g : F} {v : V} (fv : u f v) (gv : u g v)
    (eq : (d.nextTo f v).2 = (d.nextTo g v).2) : f = g := by
  by_contra n
  obtain ⟨vi,fi,k⟩ := c.ports.incoming fv
  obtain ⟨_,gi,l⟩ := c.ports.incoming gv
  rw [← eq] at gi l
  exact k ((D.opposite n vi fv fi gv gi).mpr l)

variable [Fintype F] [Fintype V] {s : F → V3 → Prop} {p : V → V3}
    (h : PolyhedralSphere s p u a)
include h

theorem tour (v : V) :
    ∃ t : Rim.Tour (linkEdges u a v), ∀ f, u f v → t.rank (.inl f) = 2*d.around v f := by
  classical
  obtain ⟨r,rv,zero⟩ := c.order.first v
  obtain ⟨m,t⟩ := maximal c
  let fs : FrameRecover.Index F := ⟨Finset.univ.toList,r,by simp⟩
  let f (i : ℕ) := (rotate fs u d.nextTo v)^[i] r
  let y (i : ℕ) := (d.nextTo (f i) v).2
  have succ (i : ℕ) : f (i+1) = rotate fs u d.nextTo v (f i) :=
    Function.iterate_succ_apply' _ _ _
  have ok (i : ℕ) (le : i ≤ m v) : u (f i) v ∧ d.around v (f i) = i := by
    induction i with
    | zero => exact ⟨rv,zero⟩
    | succ i ih =>
      obtain ⟨fv,z⟩ := ih (by omega)
      obtain ⟨n,j,k⟩ := across c.ports fs h fv
      have q := consecutive h fs c t n fv j k
      rw [succ]
      exact ⟨j,by omega⟩
  have back : f (m v + 1) = f 0 := by
    obtain ⟨fv,z⟩ := ok (m v) le_rfl
    obtain ⟨n,j,k⟩ := across c.ports fs h fv
    have q := c.order.advance n fv j k
    have le := t.bound j
    rw [succ]
    have a₀ := (ok 0 (Nat.zero_le _)).2
    exact c.order.unique j rv (by omega)
  have positive : 0 < m v := by
    by_contra! q
    have k := (across c.ports fs h rv).1
    rw [show m v = 0 by omega] at back
    exact k back.symm
  have unique {i j : ℕ} (hi : i ≤ m v) (hj : j ≤ m v) (e : f i = f j) : i = j :=
    (ok i hi).2.symm.trans ((congrArg (d.around v) e).trans (ok j hj).2)
  let w (i : ℕ) : F ⊕ V := if i % 2 = 0 then .inl (f (i/2)) else .inr (y (i/2))
  have line : Rim.Chain (linkEdges u a v) (2*m v+1) w := by
    constructor
    · intro i j hi hj e
      have li : i/2 ≤ m v := by omega
      have lj : j/2 ≤ m v := by omega
      unfold w at e
      split_ifs at e
      · have := unique li lj (Sum.inl.inj e)
        omega
      have q := incoming_unique c (ok _ li).1 (ok _ lj).1 (Sum.inr.inj e)
      have := unique li lj q
      omega
    intro i hi
    have b := (ok (i/2) (by omega)).1
    obtain ⟨vi,fi,_⟩ := c.ports.incoming b
    unfold w
    by_cases e : i % 2 = 0
    · rw [ite_eq_left e,ite_eq_right (by omega),show (i+1)/2 = i/2 by omega]
      exact ⟨b,vi,fi⟩
    rw [ite_eq_right e,ite_eq_left (by omega),show (i+1)/2 = i/2+1 by omega,succ]
    obtain ⟨_,gv,gi⟩ := across c.ports fs h b
    exact ⟨gv,vi,gi⟩
  have close : linkEdges u a v (w (2*m v+1)) (w 0) := by
    have b := (ok (m v) le_rfl).1
    obtain ⟨_,_,gi⟩ := across c.ports fs h b
    rw [← succ,back] at gi
    unfold w
    rw [ite_eq_right (by omega),ite_eq_left rfl,show (2*m v+1)/2 = m v by omega]
    exact ⟨rv,(c.ports.incoming b).1,gi⟩
  let path : Rim.Tour (linkEdges u a v) :=
    ⟨2*m v+1,w,by omega,line,close,Rim.sphere_regular h v⟩
  refine ⟨path,fun g gv => ?_⟩
  have b := t.bound gv
  have same := c.order.unique (ok _ b).1 gv (ok _ b).2
  have hit : path.f (2*d.around v g) = .inl g := by
    change w _ = _
    unfold w
    rw [ite_eq_left (by omega),show (2*d.around v g)/2 = d.around v g by omega,same]
  rw [← hit]
  exact path.at_rank (show _ ≤ 2*m v+1 by omega)

end VertexDecision.OrdinaryPolicy
