import VertexDecision.DiskShortStrictMeet

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile
open Flare StrictTree DiskStrict Branches

variable {c : Profile} {t : ℝ} {W : V3} {o i : Index} {z : V2}

namespace Path

variable (s : Path c t W o z)

def Placed (D : ShortBand.Panel → Pt → V2) :=
  ∀ u : Slot, c.Tile t W (order o u) (pinIn o u) (pinOut o u)
    (s.xyIn u) (s.xyOut u) (s.body u) (D (order o u))

theorem realize : ∃ D, s.Placed D := by
  choose f a using fun u : Slot => tile_exists (s.fits u.1) u.2
  refine ⟨fun i => f (serial o i),?_⟩
  intro u
  simp only [serial_order]
  exact a u

variable {s} {D : ShortBand.Panel → Pt → V2}

theorem Placed.metric (h : s.Placed D) : StrictTree.Metric (c.pos t W) (has c.g) D := by
  intro f
  obtain ⟨u,rfl⟩ := (order_bij o).2 f
  exact (h u).metric

theorem Placed.polygon (h : s.Placed D) (u : Slot) :
    convexHull ℝ (StrictTree.corners (has c.g) D (order o u)) = s.body u :=
  (h u).sheet

theorem Placed.join (h : s.Placed D) {u v : Slot} (e : no u + 1 = no v) :
    Link (has c.g) D (order o u) (order o v) (pinOut o u) ∧
      s.body u ∩ s.body v = {D (order o u) (pinOut o u)} := by
  obtain ⟨same,atEnd,touch⟩ := s.meetings e
  have a := (h u).right
  have b := (h v).left
  rw [← same] at b
  exact ⟨⟨a.1,b.1,a.2.trans (atEnd.trans b.2.symm)⟩,by rw [a.2,touch]⟩

theorem Placed.exact_tree (h : s.Placed D) : Exact (has c.g) D (tree o) := by
  intro f g ne
  obtain ⟨u,rfl⟩ := (order_bij o).2 f
  obtain ⟨v,rfl⟩ := (order_bij o).2 g
  rw [tree_adj,h.polygon,h.polygon]
  constructor
  · rintro (e|e)
    · exact ⟨_,h.join e⟩
    obtain ⟨⟨a,b,m⟩,e'⟩ := h.join e
    exact ⟨_,⟨b,a,m.symm⟩,by rw [Set.inter_comm,e',m]⟩
  intro sep
  have one : ∀ a b, no a = no b → a=b := by decide
  have diff : no u ≠ no v := fun t => ne (congrArg _ (one _ _ t))
  rcases diff.lt_or_gt with a|a
  · exact s.apart (by omega)
  exact (s.apart (u:=v) (v:=u) (by omega)).symm

theorem strict_layout (s : Path c t W o z) :
    ∃ D, s.Placed D ∧ StrictTree.Metric (c.pos t W) (has c.g) D ∧
      Exact (has c.g) D (tree o) := by
  obtain ⟨D,a⟩ := s.realize
  exact ⟨D,a,a.metric,a.exact_tree⟩

end Path
end VertexDecision.DiskSection.ShortBand.Profile
