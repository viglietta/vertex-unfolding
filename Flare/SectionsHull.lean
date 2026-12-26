import Flare.Surface
import Mathlib.Analysis.Convex.Hull

noncomputable section
namespace Flare

open Sections

theorem Hull.iff_convexHull {s : V3 → Prop} {p : V3} :
    Hull s p ↔ p ∈ convexHull ℝ {x | s x} := by
  constructor
  · intro h
    induction h with
    | vertex hx => exact subset_convexHull _ _ hx
    | between t ht he _ _ hx hy =>
      exact (convex_convexHull ℝ _) hx hy (sub_nonneg.mpr he.le) ht.le (by ring)
  · have hc : Convex ℝ {x | Hull s x} := by
      apply convex_iff_forall_pos.mpr
      intro x hx y hy a b ha hb he
      rw [show a = 1-b by linarith]
      exact Hull.between b hb (by linarith) hx hy
    exact fun hp => convexHull_min (s := {x | s x}) (fun _ hx => Hull.vertex hx) hc hp

namespace PolyhedralSphere

variable {V F : Type} [Fintype V] [Fintype F] {face : F → V3 → Prop}
    {pos : V → V3} {uses : F → V → Prop} {adj : V → V → Prop}
    (m : PolyhedralSphere face pos uses adj)

include m

theorem hull_inter (f g : F) :
    convexHull ℝ {x | face f x} ∩ convexHull ℝ {x | face g x} =
      convexHull ℝ {x | face f x ∧ face g x} := by
  ext p
  rw [Set.mem_inter_iff, ← Hull.iff_convexHull, ← Hull.iff_convexHull, ← Hull.iff_convexHull]
  exact m.proper f g p

theorem support_segment (f : F) (a b : V) (edge : adj a b) (ha : uses f a) (hb : uses f b) :
    ∃ l : Form, convexHull ℝ {x | face f x} ⊆ {x | 0 ≤ l.atPt x} ∧
      convexHull ℝ {x | face f x} ∩ {x | l.atPt x = 0} = segment ℝ (pos a) (pos b) := by
  obtain ⟨l,za,zb,h⟩ := m.convex f a b edge ha hb
  have lower : ∀ x, face f x → 0 ≤ l.atPt x ∧ (l.atPt x = 0 → x ∈ ({pos a,pos b} : Set V3)) := by
    rw [m.corners]
    rintro _ ⟨c,hc,rfl⟩
    by_cases ca : c = a
    · subst c; simp [za]
    by_cases cb : c = b
    · subst c; simp [zb]
    exact ⟨(h c hc ca cb).le,fun e => ((h c hc ca cb).ne' e).elim⟩
  refine ⟨l,fun x hx => (Hull.high l lower (Hull.iff_convexHull.mpr hx)).1,?_⟩
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hz⟩
    rw [← convexHull_pair]
    exact Hull.iff_convexHull.mp ((Hull.high l lower (Hull.iff_convexHull.mpr hx)).2 hz)
  · rintro x ⟨u,v,hu,hv,he,rfl⟩
    have ea : face f (pos a) := by rw [m.corners]; exact ⟨a,ha,rfl⟩
    have eb : face f (pos b) := by rw [m.corners]; exact ⟨b,hb,rfl⟩
    refine ⟨(convex_convexHull ℝ _) (subset_convexHull _ _ ea) (subset_convexHull _ _ eb)
      hu hv he,?_⟩
    change l.atPt _ = 0
    rw [show u = 1-v by linarith,affine,za,zb]
    ring

theorem shared_segment (f g : F) (a b : V) (ne : f ≠ g) (ab : a ≠ b)
    (fa : uses f a) (fb : uses f b) (ga : uses g a) (gb : uses g b) :
    convexHull ℝ {x | face f x} ∩ convexHull ℝ {x | face g x} =
      segment ℝ (pos a) (pos b) := by
  have few := (m.shared f g a b ne ab fa fb ga gb).2
  rw [m.hull_inter f g, ← convexHull_pair, m.corners]
  apply congrArg (convexHull ℝ)
  ext x
  constructor
  · rintro ⟨⟨c,hc,rfl⟩,⟨d,hd,he⟩⟩
    have dc := m.distinct he
    subst d
    rcases few c hc hd with rfl|rfl <;> simp
  · rintro (rfl|h)
    · exact ⟨⟨a,fa,rfl⟩,⟨a,ga,rfl⟩⟩
    · change x = pos b at h
      subst x
      exact ⟨⟨b,fb,rfl⟩,⟨b,gb,rfl⟩⟩

end PolyhedralSphere
end Flare

