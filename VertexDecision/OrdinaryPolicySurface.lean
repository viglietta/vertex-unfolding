import VertexDecision.OrdinaryPolicyTour

namespace VertexDecision.OrdinaryPolicy
open Flare FrameRecover Variants Relation DiskSection.Seats ContactOptions

def surface : Policy := ⟨false,true,false,false,false,false⟩

variable {F V : Type} {u : F → V → Prop} {d : Frame F V} {a : V → V → Prop}
    {D : Direction u a} (c : Faithful D d) [Fintype F] [Fintype V]
    {s : F → V3 → Prop} {p : V → V3} (h : PolyhedralSphere s p u a)

include c h

theorem from_opens (o : Rim.Opens p u a) : Unfolds surface d p u := by
  obtain ⟨z,k,w,eq,ok,clean,conn⟩ := (Rim.opens_iff_groups h).mp o
  let j (v : V) (f g : F) := u f v ∧ u g v ∧ w v f g
  have matchAt (v f g) (q : j v f g) : StrictTree.Link u (placed p u z) f g v := by
    by_cases e : f = g
    · exact ⟨q.1,q.2.1,by rw [e]⟩
    exact ok _ _ _ e q.2.2
  have reach (f g : F) : ReflTransGen (fun i r => ∃ v, j v i r) f g := by
    induction conn f g with
    | refl => exact .refl
    | @tail i r _ step ih =>
      obtain ⟨v,e⟩ := step
      by_cases b : i = r
      · exact b ▸ ih
      have g := ok v i r b e
      exact ih.tail ⟨v,g.1,g.2.1,e⟩
  have groups : Groups u (placed p u z) j :=
    ⟨fun v f fv => ⟨fv,fv,(eq v).refl _⟩,
      fun v _ _ m => ⟨m.2.1,m.1,(eq v).symm m.2.2⟩,
      fun v _ _ _ m n => ⟨m.1,n.2.1,(eq v).trans m.2.2 n.2.2⟩,matchAt,reach⟩
  refine ⟨z,k,⟨j,groups,by simp [surface],?_,by simp [surface],by simp [surface]⟩,
    by simp [Rules,surface]⟩
  intro _ v i r l b ir rl lb il rb
  obtain ⟨t,rank⟩ := tour c h v
  refine ⟨il.1,rb.1,?_⟩
  by_contra miss
  apply clean v t i l r b il.2.2 rb.2.2 miss
  rw [rank i il.1,rank l il.2.1,rank r rb.1,rank b rb.2.1]
  unfold interlace
  omega

omit c h [Fintype F] [Fintype V] in
theorem class_order {z : F → V → V2} {j : V → F → F → Prop}
    (groups : Groups u z j) (clean : OnSurface d j) {v : V} {i r l b : F}
    (il : j v i l) (rb : j v r b)
    (w : interlace (2*d.around v i) (2*d.around v l) (2*d.around v r) (2*d.around v b)) :
    j v i r := by
  have il' := groups.symmetric _ _ _ il
  have rb' := groups.symmetric _ _ _ rb
  have direct {x y p q : F} (xp : j v x p) (yq : j v y q)
      (weave : (d.around v x < d.around v y ∧ d.around v y < d.around v p ∧
          d.around v p < d.around v q) ∨
        (d.around v y < d.around v x ∧ d.around v x < d.around v q ∧
          d.around v q < d.around v p)) : j v x y := by
    rcases weave with ⟨t,k,r⟩|⟨t,k,r⟩
    · exact clean v x y p q t k r xp yq
    exact groups.symmetric _ _ _ (clean v y x q p t k r yq xp)
  unfold interlace at w
  rcases le_total (d.around v i) (d.around v l) with h|h <;>
    rcases le_total (d.around v r) (d.around v b) with k|k
  · exact direct il rb (by omega)
  · exact groups.transitive _ _ _ _ (direct il rb' (by omega)) rb'
  · exact groups.transitive _ _ _ _ il (direct il' rb (by omega))
  exact groups.transitive _ _ _ _ il
    (groups.transitive _ _ _ _ (direct il' rb' (by omega)) rb')

theorem to_opens (w : Unfolds surface d p u) : Rim.Opens p u a := by
  obtain ⟨z,k,⟨j,g,_,safe,_⟩,_⟩ := w
  let r (v : V) (f l : F) := f = l ∨ j v f l
  have eq (v : V) : Equivalence (r v) := by
    refine ⟨fun _ => .inl rfl,?_,?_⟩
    · exact fun m => m.imp Eq.symm (g.symmetric _ _ _)
    rintro i l b (rfl|m) (rfl|n)
    · exact .inl rfl
    · exact .inr n
    · exact .inr m
    exact .inr (g.transitive _ _ _ _ m n)
  let spoke := fun v => Rim.Centers.spoke (eq v)
  have use {v f l} (m : spoke v f l) : j v f l :=
    (Rim.Centers.spoke.group _ m).resolve_left m.1
  refine ⟨z,k,spoke,fun _ _ _ q => g.matchAt _ _ _ (use q),?_,?_⟩
  · intro v i l f b il fb if' ib lf lb
    obtain ⟨t,rank⟩ := tour c h v
    have x := g.matchAt _ _ _ (use il)
    have y := g.matchAt _ _ _ (use fb)
    apply t.bypass (Rim.reach_at h t x.1) (Rim.reach_at h t x.2.1)
      (Rim.reach_at h t y.1) (Rim.reach_at h t y.2.1)
      (fun e => if' (Sum.inl.inj e)) (fun e => ib (Sum.inl.inj e))
      (fun e => lf (Sum.inl.inj e)) (fun e => lb (Sum.inl.inj e))
    rw [rank i x.1,rank l x.2.1,rank f y.1,rank b y.2.1]
    intro e
    have q := class_order g (safe rfl) (use il) (use fb) e
    exact lb (il.2.symm.trans ((Rim.Centers.same (eq v) (.inr q)).trans fb.2))
  intro f l
  induction g.connected f l with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨v,q⟩ := e
    exact ih.trans (ReflTransGen.mono (fun _ _ m => ⟨v,m⟩) _ _
      (Rim.Centers.span (eq v) (.inr q)))

theorem surface_iff : Unfolds surface d p u ↔ Rim.Opens p u a :=
  ⟨to_opens c h,from_opens c h⟩

end VertexDecision.OrdinaryPolicy
