import VertexDecision.UniversalCompassPreserve

noncomputable section
namespace VertexDecision.Universal.Compass
open Flare Tilt VertexDecision.Dyadic SmallRoot
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Cap Cap.Pins Branches

variable {U K R : Type} {A : Pins U K R} {P : A.Ancestry}
    {C M : R → P2} {w : U → ℝ}

variable {v : U} {f g : R → V2} {l : Finset Expr} {t y : ℝ} {b : Bool}

theorem Local.agree (h : Local P C v f)
    (eq : ∀ i j, A.owner i = v → A.owner j = v → g i-g j = f i-f j) :
    Local P C v g := by
  have diff (i j : R) (a : A.owner i = v) (d : A.owner j = v) :
      (g i).1 - (g j).1 = (f i).1 - (f j).1 := congrArg Prod.fst (eq _ _ a d)
  refine ⟨?_,?_,?_,?_⟩
  · intro x y a d n
    exact sub_ne_zero.mp ((diff _ _ a d).symm ▸ sub_ne_zero.mpr (h.separate _ _ a d n))
  · intro x y a d n p
    rw [← sub_neg,diff _ _ a d,sub_neg]
    exact h.first _ _ a d n p
  · intro a
    have d : A.owner A.plates.start = v :=
      (A.stays A.plates.start).symm.trans ((congrArg A.owner (A.along.apply_symm_apply _)).trans a)
    have e : (g A.root).2 - (g A.plates.start).2 = (f A.root).2 - (f A.plates.start).2 :=
      congrArg Prod.snd (eq _ _ a d)
    rw [← sub_neg,e,sub_neg]
    exact h.desc a
  intro x z a d
  rw [extent,diff x (A.along x) a ((A.stays x).trans a)]
  exact h.room x z a d

theorem Local.stable (h : Local P C v (place C b t)) (a : contains C l) (ok : clear l t y) :
    Local P C v (place C b y) := by
  refine ⟨?_,?_,fun r => below a ok (h.desc r),?_⟩
  · intro x z i j d
    rcases lt_or_gt_of_ne (h.separate x z i j d) with p|p
    · exact (less a ok p).ne
    exact (less a ok p).ne'
  · exact fun x z i j d p => less a ok (h.first x z i j d p)
  intro x z i j u v f g k
  obtain ⟨m,n,r,w,e⟩ := h.room x z i j u v f g k
  exact ⟨_,_,r,w,smaller a ok x (A.along x) u v m n e⟩

theorem starts (h : A.ConvexRows (real2 ∘ C)) (a : Prototype P M w) (m : A.Same C M)
    (d : A.DistinctX (real2 ∘ M)) (k : A.Descends M) (v : U) :
    ∃ b t, Local P C v (place C b t) := by
  obtain ⟨b,t,g⟩ := match_face h a.faces m (P.entry v)
  refine ⟨b,t,(given h a m d k v).agree ?_⟩
  intro x y e f
  rw [← P.host v] at e f
  rw [Function.comp_apply,Function.comp_apply,←g _ _ e f]
  cases b <;> ext <;> simp [place,spin,real2,signed] <;> ring

end VertexDecision.Universal.Compass
