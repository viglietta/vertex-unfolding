import VertexDecision.DiskShortStrictExact
import VertexDecision.DiskStrictClear

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

theorem direct {g : V3 → V2} {a b : V2} {K : Set V2}
    (p : DiskStrict.Panel (c.foot i) (c.foot (next i)) (c.point t i)
      (c.point t (next i)) t g)
    (l : g (c.point t i) = a) (r : g (c.point t (next i)) = b)
    (e : DiskStrict.sheet (c.foot i) (c.foot (next i)) (c.point t i) (c.point t (next i)) g = K) :
    c.Tile t W (side i) (band i) (band (next i)) a b K (g ∘ c.pos t W) := by
  have h (x : V3) : DiskStrict.lateralPanel (c.foot i) (c.foot (next i)) (c.point t i)
      (c.point t (next i)) x ↔ ∃ y, has c.g (side i) y ∧ c.pos t W y = x :=
    c.indexed (side i) x
  refine ⟨fun x y u v => p.rigid _ _
    ((h _).mpr ⟨_,u,rfl⟩) ((h _).mpr ⟨_,v,rfl⟩),⟨.inl rfl,l⟩,⟨.inr rfl,r⟩,?_⟩
  rw [← e,DiskStrict.sheet,Set.image_comp]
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

private theorem cap_members (g : Fin 3) (i : Index) (x : Pt) :
    has g (cap i) x ↔ x = band i ∨ x = band (next i) ∨ x = tip := by
  rw [← cycle_has]
  simp [cycle,cap,or_comm,or_left_comm]

theorem direct_caps {s : DiskStrict.Piece} (r : Realizes c t W i s) :
    (c.Tile t W (cap i) (band (next i)) tip s.p s.w s.firstCap (capPlace i s.u s.p s.w)) ∧
    (c.Tile t W (cap (next i)) tip (band (next i)) s.w s.q s.lastCap (capPlace (next i) s.q s.v s.w)) := by
  have m := r.2.2.2
  constructor
  · obtain ⟨a,b,w,h⟩ := c.cap_placement i s.u s.p s.w
    refine ⟨?_,⟨.inr rfl,b⟩,⟨rfl,w⟩,?_⟩
    · apply tri_metric (fun x => (cap_members c.g i x).mp)
      · rw [a,b]; exact m.first
      · rw [w,b]; exact m.left
      rw [a,w]; exact m.leftSide
    rw [h]
    rfl
  obtain ⟨b,a,w,h⟩ := c.cap_placement (next i) s.q s.v s.w
  refine ⟨?_,⟨rfl,w⟩,⟨.inl rfl,b⟩,?_⟩
  · apply tri_metric (a:=band (next (next i))) (b:=band (next i)) (w:=tip)
    · intro x h
      rcases (cap_members c.g (next i) x).mp h with l|l|l
      · exact .inr (.inl l)
      · exact .inl l
      exact .inr (.inr l)
    · rw [a,b]; exact m.last
    · rw [w,b]; exact m.right
    rw [a,w]; exact m.rightSide
  rw [h]
  unfold DiskStrict.Piece.lastCap Tri
  rw [Set.pair_comm s.v s.q]


def shoulder (c : Profile) (i : Index) := base (orig c.g i)

def Positive (c : Profile) (f : ShortBand.Panel) (d : Pt → V2) :=
  if f.1 then 0 < Cell.turn (d tip) (d (band (next f.2))) (d (band f.2))
  else 0 < Cell.turn (d (band f.2)) (d (band (next f.2))) (d (shoulder c f.2))

theorem positive_side (tp : 0 < t) {g : V3 → V2}
    (p : DiskStrict.Panel (c.foot i) (c.foot (next i)) (c.point t i)
      (c.point t (next i)) t g) : Positive c (side i) (g ∘ c.pos t W) := by
  change 0 < Cell.turn (g (c.point t i)) (g (c.point t (next i))) (g (c.anchor (orig c.g i)))
  rw [← c.foot_eq]
  exact p.oriented tp (.inl rfl)

end VertexDecision.DiskSection.ShortBand.Profile.Roof
