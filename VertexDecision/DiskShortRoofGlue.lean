import VertexDecision.DiskShortRoofMixed

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

open Cap.Links
variable {D E : Type} {m : Dock D E} {M B : ℝ} {t' : D → ℝ} {N : ℕ}
    {u v w : End E} {d f : D}

structure Rig [Fintype D] (m : Dock D E) (M B : ℝ) (t' : D → ℝ) (N : ℕ) where
  big : 10000 ≤ M
  base : 0 < B
  count : 2 ≤ N
  timing : m.Descending M B N t'
  slot : End E → Index
  distinct : ∀ u v, m.G.port u = m.G.port v → slot u = slot v → u = v
  jar : ∀ d, Jar M (t' d) (slot (entry m d))
  fair : ∀ v, (jar (m.G.port v)).accepts (slot v)
  unit : E → Design M B

variable [Fintype D] (H : Rig m M B t' N)

structure Glued (H : Rig m M B t' N) (R : E → V2 → V2) (S : D → V2 → V2) : Prop where
  stable : ∀ e, rigid (R e)
  straight : ∀ d, preserve (S d)
  apart : ∀ e f, e ≠ f → Disjoint (R e '' (H.unit e).region) (R f '' (H.unit f).region)
  separated : ∀ d f, d ≠ f → Disjoint (S d '' (H.jar d).full) (S f '' (H.jar f).full)
  join : ∀ v : End E, R v.1 ((H.unit v.1).endPt v.2) =
    S (m.G.port v) ((H.jar (m.G.port v)).atPin (H.slot v))
  contacts : ∀ e d x, x ∈ R e '' (H.unit e).region → x ∈ S d '' (H.jar d).full →
    ∃ b, d = m.G.port (e,b) ∧ x = R e ((H.unit e).endPt b)

theorem glue : ∃ R S, Glued H R S := by
  choose P A stable region heads tails using fun e => (H.unit e).align H.base (source m e).2
  let s : Stock m M B t' N := ⟨H.big,H.base,H.count,H.timing,H.slot,H.distinct,H.jar,H.fair,P⟩
  let R := fun e => s.fit e ∘ A e
  have unit (e : E) : R e '' (H.unit e).region = s.part e := by
    unfold R
    rw [Set.image_comp,← region e]
    rfl
  have touch (v : End E) : R v.1 ((H.unit v.1).endPt v.2) = s.loc v := by
    have a : v = source m v.1 ∨ v = opp (source m v.1) := by
      rcases v with ⟨i,b⟩
      simp only [source,opp]
      cases b <;> split <;> simp
    have p := s.head_pin v.1
    have r := s.tail_pin v.1
    change s.fit _ (A _ _) = _
    rcases a with e|e
    · rw [congrArg Prod.snd e,heads]
      exact p.trans (congrArg _ e.symm)
    rw [show v.2 = ! (source m v.1).2 from congrArg Prod.snd e,tails]
    exact r.trans (congrArg _ e.symm)
  refine ⟨R,s.garden.pose (P m.s),fun e => (s.motion e).rigid.comp (stable e),
    s.garden.intact (P m.s),?_,fun _ _ h => s.alone h,touch,?_⟩
  · intro e f ne
    rw [unit,unit]
    exact s.clear ne
  intro e d x hx hy
  rw [unit] at hx
  obtain ⟨b,k,g⟩ := s.mixed hx hy
  exact ⟨b,k,g.trans (touch (e,b)).symm⟩

end VertexDecision.DiskSection.ShortBand.Profile.Roof
