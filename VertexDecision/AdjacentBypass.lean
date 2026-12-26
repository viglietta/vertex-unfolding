import VertexDecision.RimPrefix

noncomputable section
namespace VertexDecision.Rim
open Flare Relation VertexDecision.Topology
open scoped Classical

variable {X : Type} {R : X → X → Prop}

private theorem trim (r : Regular R) {x y u v w : X} (uv : R u v) (vw : R v w)
    (diff : u ≠ w) (xu : x ≠ u) (xv : x ≠ v) (xw : x ≠ w)
    (yu : y ≠ u) (yv : y ≠ v) (yw : y ≠ w) (path : ReflTransGen R x y)
    [Fintype X] : Bypass R x y u w := by
  have h := cycle_detour r.simple r.both r.degree path xu yu
  have one {z : X} (e : omitAt R u v z) : z = w :=
    (two_exhaust (r.degree _ _ vw) (r.both _ _ uv) vw diff e.1).resolve_left e.2.2
  have no : ReflTransGen (omitAt (omitAt R u) v) x y := by
    apply detour (fun t k => r.simple t k.1)
      (fun _ _ k => ⟨r.both _ _ k.1,k.2.2,k.2.1⟩) _ h xv yv
    intro a b p q
    rw [one p,one q]
  have away : ReflTransGen (omitAt (omitAt (omitAt R u) v) w) x y := by
    apply detour (fun t k => r.simple t k.1.1)
      (fun _ _ k => ⟨⟨r.both _ _ k.1.1,k.1.2.2,k.1.2.1⟩,k.2.2,k.2.1⟩) _ no xw yw
    intro a b p q
    have eq : b = a := (two_exhaust (r.degree _ _ p.1.1) (r.both _ _ vw)
      p.1.1 p.2.2.symm q.1.1).resolve_left q.2.2
    rw [eq]
  exact ReflTransGen.mono (fun _ _ e => ⟨e.1.1.1,e.1.1.2.1,e.2.1,e.1.1.2.2,e.2.2⟩) x y away

variable {V F : Type} [Fintype V] [Fintype F] {face : F → V3 → Prop} {pos : V → V3}
    {uses : F → V → Prop} {adj : V → V → Prop}
    {f g a b : F} {p q : V3} {i : V}

private theorem through_edge (sphere : PolyhedralSphere face pos uses adj)
    (fg : f ≠ g) (pq : p ≠ q)
    (fp : face f p) (gp : face g p) (fq : face f q) (gq : face g q) (pi : p = pos i) :
    ∃ v, linkEdges uses adj i (.inl f) (.inr v) ∧ linkEdges uses adj i (.inr v) (.inl g) := by
  rw [sphere.corners] at fp gp fq gq
  obtain ⟨x,hx,ex⟩ := fp
  obtain ⟨y,hy,ey⟩ := gp
  obtain ⟨v,hv,ev⟩ := fq
  obtain ⟨u,hu,eu⟩ := gq
  have xi := sphere.distinct (ex.trans pi)
  have yi := sphere.distinct (ey.trans pi)
  have uv := sphere.distinct (eu.trans ev.symm)
  subst x y u
  have iv : i ≠ v := fun e => pq (pi.trans ((congrArg pos e).trans ev))
  have edge := (sphere.shared _ _ _ _ fg iv hx hv hy hu).1
  exact ⟨v,⟨hx,edge,hv⟩,hy,edge,hu⟩

theorem adjacent_bypass (sphere : PolyhedralSphere face pos uses adj)
    (pq : p ≠ q) (fp : face f p) (gp : face g p) (fq : face f q) (gq : face g q)
    (pi : p = pos i) (fa : f ≠ a) (fb : f ≠ b) (ga : g ≠ a) (gb : g ≠ b) :
    Bypass (linkEdges uses adj i) (.inl f) (.inl g) (.inl a) (.inl b) := by
  by_cases e : f = g
  · subst g
    exact ReflTransGen.refl
  obtain ⟨v,u,w⟩ := through_edge sphere e pq fp gp fq gq pi
  exact ReflTransGen.tail
    (ReflTransGen.single ⟨u,(fun j => fa (Sum.inl.inj j)),(fun j => fb (Sum.inl.inj j)),by simp,by simp⟩)
    ⟨w,by simp,by simp,(fun j => ga (Sum.inl.inj j)),(fun j => gb (Sum.inl.inj j))⟩

theorem adjacent_deleted (sphere : PolyhedralSphere face pos uses adj)
    (pq : p ≠ q) (fp : face f p) (gp : face g p) (fq : face f q) (gq : face g q)
    (pi : p = pos i) (fa : f ≠ a) (fb : f ≠ b) (ga : g ≠ a) (gb : g ≠ b)
    (ai : uses a i) (bi : uses b i) :
    Bypass (linkEdges uses adj i) (.inl a) (.inl b) (.inl f) (.inl g) := by
  have path := sphere.links i (.inl a) (.inl b) ai bi
  have r := sphere_regular sphere i
  by_cases e : f = g
  · subst g
    have h := cycle_detour r.simple r.both r.degree path
      (show Sum.inl a ≠ Sum.inl f from fun q => fa (Sum.inl.inj q).symm)
      (fun q => fb (Sum.inl.inj q).symm)
    exact ReflTransGen.mono (fun _ _ e => ⟨e.1,e.2.1,e.2.1,e.2.2,e.2.2⟩) _ _ h
  obtain ⟨v,u,w⟩ := through_edge sphere e pq fp gp fq gq pi
  exact trim r u w (fun q => e (Sum.inl.inj q))
    (fun q => fa (Sum.inl.inj q).symm) (by simp) (fun q => ga (Sum.inl.inj q).symm)
    (fun q => fb (Sum.inl.inj q).symm) (by simp) (fun q => gb (Sum.inl.inj q).symm) path

end VertexDecision.Rim
