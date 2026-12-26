import Flare.Embedding
import Flare.Boundary

noncomputable section
namespace Flare.Stack.Body
open Sections Relation

variable {n : ℕ} (m : Body n)

theorem sphere : PolyhedralSphere m.face m.pointAt (Uses m.b.o) (Adjoins m.b.o) where
  distinct := m.injective
  corners := funext fun f => funext fun p => propext (m.encoded f p)
  planar := m.planar
  occupied := face_nonempty m.b.o
  surface := by
    rintro ⟨v,k⟩
    obtain ⟨f,h⟩ := panels_cover k
    exact ⟨.inr (v,f),rfl,h⟩
  simple := adjoins_irrefl m.b.o
  both := adjoins_symm m.b.o
  twoSides := corner_two m.b.o
  boundary := face_connected m.b.o
  convex := m.convex
  proper := m.proper
  shared := fun f g a b ne diff h i j k =>
    ⟨common_edge m.b.o f g a b ne diff h i j k,
     fun c => common_limit m.b.o f g a b c ne diff h i j k⟩
  nonflat := fun f g a _ ne _ u _ w _ => m.nonflat f g a ne u w
  closed := edge_two m.b.o
  links := links_whole m.b.o
  connected := graph_connected m.b.o
  euler := euler m.b.o
  size := by
    rw [Fintype.card_prod,vertex_count,corner_count]
    omega
  threeConnected := three_connected m.b.o

theorem lower (h : Bounds m.face) (L : Layout m.face) (k : ℕ) (p : L.pieces k) :
    2*n + 2 ≤ k :=
  (L.family_bound h n (facet_count n) (vertex_count n) panel_count).2 k p

end Flare.Stack.Body
