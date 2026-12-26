import VertexDecision.DiskShortRoofDirect
import VertexDecision.DiskShortBuild
import VertexDecision.DiskShortMetricClear

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

def Front (s : DiskStrict.Piece) (c : Profile) (t : ℝ) (W : V3)
    (i : Index) (r : Bool) (d : Pt → V2) :=
  ∃ g : V3 → V2,
    DiskStrict.Panel (c.foot i) (c.foot (next i)) (c.point t i) (c.point t (next i)) t g ∧
    g (c.point t i) = s.base r ∧ g (c.point t (next i)) = s.last r ∧
    DiskStrict.sheet (c.foot i) (c.foot (next i)) (c.point t i) (c.point t (next i)) g = s.face r ∧
    d = g ∘ c.pos t W

open Profile.Path

theorem local_build (tp : 0 < t) {s : DiskStrict.Piece}
    (r : Realizes c t W i s) (k : Fin 4) :
    ∃ D, c.Tile t W (selected i k) (firstPin i k) (lastPin i k)
      (firstPos s k) (lastPos s k) (closed s k) D ∧
      Positive c (selected i k) D ∧
      (k = 0 → Front s c t W i false D) ∧
      (k = 3 → Front s c t W (next i) true D) := by
  rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k with
    rfl|rfl|rfl|rfl
  · obtain ⟨g,p,l,h,e⟩ := r.1
    exact ⟨_,direct p l h e,positive_side tp p,fun _ => ⟨g,p,l,h,e,rfl⟩,fun h => by contradiction⟩
  · refine ⟨_,(direct_caps r).1,?_,fun h => by contradiction,fun h => by contradiction⟩
    obtain ⟨a,b,w,_⟩ := c.cap_placement i s.u s.p s.w
    simp only [Positive,selected,cap,ite_true,w,b,a]
    exact r.2.2.2.direction₁
  · refine ⟨_,(direct_caps r).2,?_,fun h => by contradiction,fun h => by contradiction⟩
    obtain ⟨b,a,w,_⟩ := c.cap_placement (next i) s.q s.v s.w
    simp only [Positive,selected,cap,ite_true,w,b,a]
    exact r.2.2.2.direction₂
  obtain ⟨g,p,l,h,e⟩ := r.2.1
  exact ⟨_,direct p l h e,positive_side tp p,fun h => by contradiction,fun _ => ⟨g,p,l,h,e,rfl⟩⟩

structure Stage (s : Path c t W o z) (D : ShortBand.Panel → Pt → V2) : Prop where
  laid : s.Placed D
  turns : ∀ f, Positive c f (D f)
  face : ∀ j : Fin 11 × Bool,
    Front (s.part j.1) c t W (label o j) j.2 (D (side (label o j)))

theorem stage (s : Path c t W o z) (tp : 0 < t) : ∃ D, Stage s D := by
  choose d a b l r using fun u : Slot => local_build tp (s.fits u.1) u.2
  refine ⟨fun i => d (serial o i),?_,?_,?_⟩
  · intro u
    simp only [serial_order]
    exact a u
  · intro f
    obtain ⟨u,rfl⟩ := (order_bij o).2 f
    rw [serial_order]
    exact b u
  rintro ⟨j,_|_⟩
  · change Front _ c t W _ false (d (serial o (order o (j,0))))
    rw [serial_order]
    exact l (j,0) rfl
  change Front _ c t W _ true (d (serial o (order o (j,3))))
  rw [serial_order]
  exact r (j,3) rfl

variable {s : Path c t W o z} {D : ShortBand.Panel → Pt → V2}

def seat (c : Profile) (D : ShortBand.Panel → Pt → V2) (i : Index) := D (side i) (shoulder c i)

theorem Stage.safe (h : Stage s D) (near : c.Close t) (ok : c.C.Valid q)
    (tp : 0 < t) (j : Fin 11 × Bool) : s.Safe j (seat c D (label o j)) := by
  apply s.safe c.C.big tp (near.margins ok tp)
  obtain ⟨g,p,l,r,e,d⟩ := h.face j
  refine ⟨g,p,l,r,e,?_⟩
  rw [seat,d,c.foot_eq]
  rfl

def triangle (c : Profile) (i : Index) := orig c.g i = orig c.g (next i)

theorem Stage.peak (h : Stage s D) (tp : 0 < t) (tr : triangle c i)
    (y : V2) (hy : y ∈ convexHull ℝ (StrictTree.corners (has c.g) D (side i))) :
    y.2 ≤ (seat c D i).2 ∧ (y.2 = (seat c D i).2 → y = seat c D i) := by
  obtain ⟨j,rfl⟩ := (labels o).2 i
  obtain ⟨g,p,l,r,e,d⟩ := h.face j
  have eq : c.foot (next (label o j)) = c.foot (label o j) := by
    rw [c.foot_eq,c.foot_eq,tr]
  rw [eq] at p
  rw [seat,d]
  rw [StrictTree.corners,d,Set.image_comp] at hy
  have sub : c.pos t W '' {x | has c.g (side (label o j)) x} ⊆
      {x | DiskStrict.lateralPanel (c.foot (label o j)) (c.foot (label o j))
        (c.point t (label o j)) (c.point t (next (label o j))) x} := by
    intro x hx
    have r : DiskStrict.lateralPanel (c.foot (label o j)) (c.foot (next (label o j)))
        (c.point t (label o j)) (c.point t (next (label o j))) x :=
      (c.indexed (side (label o j)) x).mpr hx
    rw [eq] at r
    exact r
  have peak := p.highest tp y (convexHull_mono (Set.image_mono sub) hy)
  rw [c.foot_eq] at peak
  exact peak

end VertexDecision.DiskSection.ShortBand.Profile.Roof
