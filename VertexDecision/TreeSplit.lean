import VertexDecision.Sectors

noncomputable section
namespace VertexDecision.Cap.Pins.Sectors
open Flare
open scoped Classical

variable {U K R : Type} {A : Pins U K R} {P : A.Ancestry} {X : A.Bottom → V2}
    {I : U → Set ℝ} [Fintype R] (h : Sectors P X I)
include h

theorem above {u t v : U} (g : P.Child u t) (b : P.Below t v) :
    A.splitAt v u X := by
  obtain ⟨n,f,r⟩ := h.exit _ _ g
  have a : A.plates.uses u (A.point (P.port t)) := ⟨_,(P.source t).trans g.2,rfl⟩
  have c : A.plates.uses t (A.point (P.port t)) := ⟨_,P.host t,P.joint t⟩
  have d : ∀ x, A.plates.uses v x →
      dot2 n (A.site X (P.port t)) ≤ dot2 n (X x) ∧
      (dot2 n (X x) = dot2 n (A.site X (P.port t)) → A.plates.uses u x ∧ v = t) := by
    rintro _ ⟨x,hx,rfl⟩
    have k := h.downstream g.1 b f x hx
    refine ⟨k.1,fun eq => ?_⟩
    obtain ⟨e,rfl⟩ := k.2 eq.symm
    exact ⟨by change A.plates.uses u (A.point (P.entry t)); rw [P.joint]; exact a,e⟩
  have e : ∀ x, A.plates.uses u x →
      dot2 n (X x) ≤ dot2 n (A.site X (P.port t)) ∧
      (dot2 n (X x) = dot2 n (A.site X (P.port t)) → A.plates.uses t x) := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases eq : x = P.port t
    · subst x
      exact ⟨le_rfl,fun _ => c⟩
    · have l := r x hx eq
      exact ⟨le_of_lt l,fun z => (ne_of_lt l z).elim⟩
  by_cases vt : v = t
  · refine ⟨n,dot2 n (A.site X (P.port t)),?_,?_⟩
    · exact fun x hx => ⟨sub_nonneg.mpr (d x hx).1,fun eq => ((d x hx).2 eq).1⟩
    · exact fun x hx => ⟨sub_nonpos.mpr (e x hx).1,vt.symm ▸ (e x hx).2⟩
  · have neg (p : V2) : dot2 (-n) p = -dot2 n p := by simp [dot2,add_comm]
    apply split_reverse
    apply split_between (-n) (-dot2 n (A.site X (P.port t))) _ _ _ (P.host v)
    · intro x hx
      rw [neg]
      exact neg_le_neg (e x hx).1
    · intro x hx
      rw [neg]
      exact neg_lt_neg ((d x hx).1.lt_of_ne fun z => vt ((d x hx).2 z.symm).2)

theorem separate (u v : U) (ne : u ≠ v) : A.splitAt u v X := by
  rcases P.branch ne with ⟨a,f,t⟩|⟨a,f,t⟩|⟨p,a,b,f,g,e,t,r⟩
  · exact split_reverse (h.above f t)
  · exact h.above f t
  obtain ⟨n,w,z,q⟩ := h.apart _ _ _ f g e
  apply split_between n (dot2 n (A.site X (P.port a))) _ _ _ (P.host v)
  · rintro _ ⟨x,hx,rfl⟩
    exact (h.downstream f.1 t w x hx).1
  · rintro _ ⟨x,hx,rfl⟩
    have k := (h.downstream g.1 r z x hx).1
    have neg (p : V2) : dot2 (-n) p = -dot2 n p := by simp [dot2,add_comm]
    rw [neg,neg,neg_le_neg_iff] at k
    exact k.trans_lt q

end VertexDecision.Cap.Pins.Sectors
