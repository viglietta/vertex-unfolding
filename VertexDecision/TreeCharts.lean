import VertexDecision.ClearRays
import VertexDecision.Axis

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Tilt
open scoped Classical

variable {U K R : Type} {A : Pins U K R} {C : R → P2} {N : R → V2} {B : ℚ}
    {P : A.Ancestry} [Fintype K]

def Band.normal (F : Band) : P2 := (F.mid,F.radius-1)

theorem Band.carry_dot (F : Band) (n v : V2) :
    dot2 (F.carry n) (shear (real2 F.normal) v) = (F.radius:ℝ) * dot2 n v := by
  simp [dot2,carry,shear,real2,normal]
  ring

theorem Band.rising (F : Band) (v : V2) (dx : 0 < v.1) :
    slope (shear (real2 F.normal) v) = F.act (slope v) := by
  simp [slope,shear,act,real2,normal]
  field_simp
  ring

def picture (A : Pins U K R) (C : R → P2) (F : U → Band) :=
  A.view C (Band.normal ∘ F) 0

theorem higher {F : U → Band} {x y : R} (e : A.owner x = A.owner y)
    {n : V2} (h : dot2 n (real2 (C x) - real2 (C y)) < 0) :
    strictly ((F (A.owner x)).carry n) (A.site (A.picture C F) x) (A.site (A.picture C F) y) := by
  let f := F (A.owner x)
  have k : dot2 (f.carry n) (A.site (A.picture C F) x - A.site (A.picture C F) y) < 0 := by
    unfold picture
    rw [A.initial_difference _ _ _ _ e,Function.comp_apply,f.carry_dot]
    exact mul_neg_of_pos_of_neg f.positive h
  unfold strictly
  simp only [dot2,Prod.fst_sub,Prod.snd_sub,f] at k ⊢
  linarith

theorem picture_inside {F : U → Band} {v : U} {n : V2} {L : ℚ}
    (f : P.Forward (real2 ∘ C)) (a : v ≠ P.root)
    (acc : accepts n ((F v).slopes L))
    (x : R) (e : A.owner x = v) (ne : x ≠ P.entry v)
    (small : |slope (real2 (C x)-real2 (C (P.entry v)))| ≤ (L:ℝ)) :
    strictly n (A.site (A.picture C F) (P.entry v)) (A.site (A.picture C F) x) := by
  have g : 0 < (real2 (C x)-real2 (C (P.entry v))).1 := sub_pos.mpr (f v a x e ne)
  have b : 0 < dot2 n (A.site (A.picture C F) x - A.site (A.picture C F) (P.entry v)) := by
    unfold picture
    rw [A.initial_difference _ _ _ _ (e.trans (P.host v).symm),Function.comp_apply,e]
    refine slope_pos (v := shear (real2 (F v).normal) (real2 (C x)-real2 (C (P.entry v)))) g ?_
    rw [Band.rising _ _ g]
    exact acc _ ⟨_,small,rfl⟩
  unfold strictly
  simp only [dot2,Prod.fst_sub,Prod.snd_sub] at b ⊢
  linarith

theorem picture_side (F : U → Band) (h : A.ConvexRows (real2 ∘ C)) :
    A.ConvexRows (A.site (A.picture C F)) := by
  intro x y a b c
  unfold picture
  rw [A.initial_turn _ _ _ _ a]
  apply mul_pos _ (h x y a b c)
  simpa [Band.normal,real2] using (F (A.owner x)).positive

variable [Fintype R]

theorem siblings {L : ℚ} {h : 0 < L} (F : U → Band)
    (good : A.Supports (real2 ∘ C) N B) {p a b : U}
    (f : P.Child p a) (g : P.Child p b)
    (split : ∀ u v, P.Child u v →
      F v = (F u).next (guide (real2 ∘ C) N B (P.port v)) h)
    (less : (real2 (C (P.port a))).1 < (real2 (C (P.port b))).1) :
    ∃ n, accepts n ((F a).slopes L) ∧ accepts (-n) ((F b).slopes L) ∧
      strictly n (A.site (A.picture C F) (P.port b)) (A.site (A.picture C F) (P.port a)) := by
  let m := blade (real2 ∘ C) N B (P.port a)
  have e := (P.source b).trans g.2
  refine ⟨(F p).carry m,?_,?_,?_⟩
  · rw [split p a f]
    exact (F p).outward _ (fun _ hz => blade_front hz)
  · rw [split p b g,← Band.neg]
    exact (F p).outward _ (fun _ hz => blade_back good (p := P.port a) (q := P.port b) less hz)
  · have t := higher (C := C) (F := F) (e.trans ((P.source a).trans f.2).symm)
      (blade_cuts good (p := P.port a) (q := P.port b) less)
    rw [e] at t
    exact t

end VertexDecision.Cap.Pins
