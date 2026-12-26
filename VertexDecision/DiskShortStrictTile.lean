import VertexDecision.DiskShortMetricClear
import VertexDecision.DiskShortIndexed
import VertexDecision.StrictTree

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile
open Flare StrictTree DiskStrict Branches

variable {c : Profile} {t : ℝ} {W : V3} {o i : Index} {z : V2}

structure Tile (c : Profile) (t : ℝ) (W : V3) (f : ShortBand.Panel) (l r : Pt)
    (a b : V2) (K : Set V2) (D : Pt → V2) : Prop where
  metric : ∀ x y, has c.g f x → has c.g f y → sq2 (D x-D y) = sq3 (c.pos t W x-c.pos t W y)
  left : has c.g f l ∧ D l = a
  right : has c.g f r ∧ D r = b
  sheet : convexHull ℝ (D '' {x | has c.g f x}) = K

theorem lateral_tile {g : V3 → V2} {a b : V2} {K : Set V2}
    (p : DiskStrict.Panel (c.foot i) (c.foot (next i)) (c.point t i)
      (c.point t (next i)) t g)
    (l : g (c.point t i) = a) (r : g (c.point t (next i)) = b)
    (e : sheet (c.foot i) (c.foot (next i)) (c.point t i) (c.point t (next i)) g = K) :
    ∃ D, c.Tile t W (side i) (band i) (band (next i)) a b K D := by
  have h (x : V3) : lateralPanel (c.foot i) (c.foot (next i)) (c.point t i)
      (c.point t (next i)) x ↔ ∃ y, has c.g (side i) y ∧ c.pos t W y = x :=
    c.indexed (side i) x
  refine ⟨g ∘ c.pos t W,fun x y u v => p.rigid _ _
    ((h _).mpr ⟨_,u,rfl⟩) ((h _).mpr ⟨_,v,rfl⟩),⟨.inl rfl,l⟩,⟨.inr rfl,r⟩,?_⟩
  rw [← e,sheet,Set.image_comp]
  refine congrArg (fun X : Set V3 => convexHull ℝ (g '' X)) ?_
  ext x
  exact (h x).symm

private theorem swap2 (x y : V2) : sq2 (x-y) = sq2 (y-x) := by
  simp [sq2,dot2]
  ring

private theorem swap3 (x y : V3) : sq3 (x-y) = sq3 (y-x) := by
  simp [sq3,dot3]
  ring

private theorem tri_metric {X : Type} {u : X → Prop} {p : X → V3} {d : X → V2}
    {a b w : X} (all : ∀ x, u x → x = a ∨ x = b ∨ x = w)
    (ab : sq2 (d a-d b) = sq3 (p a-p b)) (wb : sq2 (d w-d b) = sq3 (p w-p b))
    (aw : sq2 (d a-d w) = sq3 (p w-p a)) :
    ∀ x y, u x → u y → sq2 (d x-d y) = sq3 (p x-p y) := by
  intro x y hx hy
  rcases all x hx with rfl|rfl|rfl <;> rcases all y hy with rfl|rfl|rfl
  · simp [sq2,dot2,sq3,dot3]
  · exact ab
  · exact aw.trans (swap3 _ _)
  · exact (swap2 _ _).trans (ab.trans (swap3 _ _))
  · simp [sq2,dot2,sq3,dot3]
  · exact (swap2 _ _).trans (wb.trans (swap3 _ _))
  · exact (swap2 _ _).trans aw
  · exact wb
  simp [sq2,dot2,sq3,dot3]

private theorem cap_members (c : Profile) (i : Index) (x : Pt) :
    has c.g (cap i) x ↔ x = band i ∨ x = band (next i) ∨ x = tip := by
  rw [← cycle_has]
  simp [cycle,cap,or_comm,or_left_comm]

def capPlace (i : Index) (a b w : V2) : Pt → V2 :=
  fun x => if x = tip then w else if x = band i then a else b

theorem cap_placement (c : Profile) (i : Index) (a b w : V2) :
    let d := capPlace i a b w
    d (band i) = a ∧ d (band (next i)) = b ∧ d tip = w ∧
    d '' {x | has c.g (cap i) x} = {w,b,a} := by
  have n : band (next i) ≠ band i := by simp [band,next_ne]
  have e : capPlace i a b w (band i) = a := by simp [capPlace,band,tip]
  have f : capPlace i a b w (band (next i)) = b := by simp [capPlace,n,show band (next i) ≠ tip by simp [tip,band]]
  have h : capPlace i a b w tip = w := by simp [capPlace]
  refine ⟨e,f,h,?_⟩
  rw [show {x | has c.g (cap i) x} = {tip,band (next i),band i} by
    ext x
    simp [cap_members,or_comm,or_left_comm]]
  simp [e,f,h]

theorem cap_tiles {s : Piece} (r : Realizes c t W i s) :
    (∃ D, c.Tile t W (cap i) (band (next i)) tip s.p s.w s.firstCap D) ∧
    (∃ D, c.Tile t W (cap (next i)) tip (band (next i)) s.w s.q s.lastCap D) := by
  have m := r.2.2.2
  constructor
  · obtain ⟨a,b,w,h⟩ := c.cap_placement i s.u s.p s.w
    refine ⟨capPlace i s.u s.p s.w,?_,⟨.inr rfl,b⟩,⟨rfl,w⟩,?_⟩
    · apply tri_metric (fun x => (c.cap_members i x).mp)
      · rw [a,b]; exact m.first
      · rw [w,b]; exact m.left
      rw [a,w]; exact m.leftSide
    rw [h]
    rfl
  obtain ⟨b,a,w,h⟩ := c.cap_placement (next i) s.q s.v s.w
  refine ⟨capPlace (next i) s.q s.v s.w,?_,⟨rfl,w⟩,⟨.inl rfl,b⟩,?_⟩
  · apply tri_metric (a:=band (next (next i))) (b:=band (next i)) (w:=tip)
    · intro x h
      rcases (c.cap_members (next i) x).mp h with l|l|l
      · exact .inr (.inl l)
      · exact .inl l
      exact .inr (.inr l)
    · rw [a,b]; exact m.last
    · rw [w,b]; exact m.right
    rw [a,w]; exact m.rightSide
  rw [h]
  unfold Piece.lastCap Tri
  rw [Set.pair_comm s.v s.q]

end VertexDecision.DiskSection.ShortBand.Profile
