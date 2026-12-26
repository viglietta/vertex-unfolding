import VertexDecision.TreeCharts

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Tilt
open scoped Classical

variable {U K R : Type} {A : Pins U K R} {C : R → P2} {N : R → V2} {B : ℚ}
    {P : A.Ancestry} [Fintype K] [Fintype R]

theorem directions_at (g : A.DistinctX (real2 ∘ C)) (f : P.Forward (real2 ∘ C))
    (good : A.Supports (real2 ∘ C) N B) (a : 0 < margin R B) :
    let F := P.frame (margin R B) a (guide (real2 ∘ C) N B)
    Sectors P (A.picture C F) (fun u => (F u).slopes (margin R B)) := by
  let Y := real2 ∘ C
  let L := margin R B
  have lim : (B:ℝ) < L := margin_big
  let k := guide Y N B
  let F := P.frame L a k
  have sub : ∀ u v, P.Child u v → F v = (F u).next (k (P.port v)) a :=
    fun _ _ p => P.refine_frame L a k p
  change Sectors P (A.picture C F) (fun u => (F u).slopes L)
  refine ⟨?_,?_,?_,?_⟩
  · intro u v p m e
    change m ∈ (F v).slopes L at e
    rw [sub u v p] at e
    obtain ⟨z,t,rfl⟩ := (F u).member e
    exact ⟨_,guide_bound good.pos _ t,rfl⟩
  · intro v e n h x hx ne
    exact picture_inside f e h x hx ne ((good.chords x (P.entry v)).trans lim).le
  · intro u v p
    have e := (P.source v).trans p.2
    refine ⟨(F u).carry (N (P.port v)),?_,?_⟩
    · rw [sub _ _ p]
      exact (F u).outward _ (fun _ t => aim good t)
    · intro x hx ne
      have h := hx.trans e.symm
      have r := higher (C := C) (F := F) h (good.top _ _ h ne)
      rw [hx] at r
      exact r
  · intro p u v q r ne
    have e := ((P.source u).trans q.2).trans ((P.source v).trans r.2).symm
    have diff := g _ _ e (fun z => ne (P.port_inj q.1 r.1 z))
    rcases lt_or_gt_of_ne diff with b|b
    · exact siblings F good q r sub b
    · obtain ⟨n,x,y,z⟩ := siblings (C := C) F good r q sub b
      refine ⟨-n,y,by simpa using x,?_⟩
      have neg (p : V2) : dot2 (-n) p = -dot2 n p := by simp [dot2,add_comm]
      unfold strictly
      rw [neg,neg,neg_lt_neg_iff]
      exact z

theorem directions (g : A.DistinctX (real2 ∘ C)) (f : P.Forward (real2 ∘ C))
    (good : A.Supports (real2 ∘ C) N B) :
    ∃ F : U → Band, Sectors P (A.picture C F) (fun u => (F u).slopes (margin R B)) := by
  have a : 0 < margin R B := by
    exact_mod_cast (lt_trans (show (0:ℝ) < B by
      exact_mod_cast zero_lt_one.trans good.pos) (margin_big (R:=R)))
  exact ⟨_,directions_at g f good a⟩

theorem draw_tree (h : A.ConvexRows (real2 ∘ C)) (g : A.DistinctX (real2 ∘ C))
    (f : P.Forward (real2 ∘ C)) : ∃ n, A.Drawing (A.view C n 0) := by
  obtain ⟨N,B,good⟩ := A.supports _ h g
  obtain ⟨F,H⟩ := directions g f good
  exact ⟨Band.normal ∘ F,picture_side F h,H.separate⟩

end VertexDecision.Cap.Pins
