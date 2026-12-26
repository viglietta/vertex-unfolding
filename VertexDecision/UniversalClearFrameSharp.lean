import VertexDecision.UniversalClearFrameSpacing

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

open VertexDecision.Universal.Wire (Sheet route)
variable {h : 0 < u} {M : Sheet u h Q → Motion} {D : Design Q s}

open VertexDecision.Universal.Wire (Frame)

variable {c : V2} {S T : Set V2} {g k : Pt} {l t : Frame u h Q} {v : XY}

theorem sharp_corner (hu : 0 < u) (a : step g k)
    (b : Diamond (center g + c) S) (d : Box (realPt (g+k) + c) (1/8) T)
    (hx : x ∈ convexHull ℝ S) (hy : x ∈ convexHull ℝ T) :
    x = read u (Trunk.post u g k) + c := by
  have p {A B : ℝ} (e : |A|+|B| ≤ 7/8) :
      -(7/8) ≤ A+B ∧ A+B ≤ 7/8 ∧ -(7/8) ≤ A-B ∧ A-B ≤ 7/8 := by
    repeat' apply And.intro
    all_goals linarith only [e,le_abs_self A,neg_le_abs A,le_abs_self B,neg_le_abs B]
  have q := p (b.hull x hx)
  have w := d.hull x hy
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq,abs_le,abs_le] at w
  rw [(Trunk.post_ok u g k).read_eq hu]
  have r := Trunk.near_iff.mpr a
  simp only [Trunk.neighbors,List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with rfl|rfl|rfl|rfl <;> simp [realPt,center,Prod.ext_iff] at q w ⊢ <;>
    constructor <;> linarith only [q,w]

def FramePin (l t : Frame u h Q) (v : XY) :=
  Wire.contact l t v ∈ (Wire.frame u h Q).pins ∨ Wire.contact t l v ∈ (Wire.frame u h Q).pins

theorem FramePin.symm (a : FramePin l t v) : FramePin t l v := Or.symm a

theorem FramePin.owners (a : FramePin l t v) : owner l = owner t := by
  rcases a with a|a
  · exact pin_owners _ a
  exact (pin_owners _ a).symm

theorem FramePin.corner (a : FramePin l t v) : v ∈ Wire.points u h Q (.inl l) := by
  rcases a with a|a
  · exact (Outlet.marked _ a).1
  exact (Outlet.marked _ a).2

theorem FramePin.hull (a : FramePin l t v) (tr : Transport D M) :
    read u v + D.pos (owner l) ∈ convexHull ℝ (sheetArea M (.inl l)) :=
  subset_convexHull ℝ _ ⟨_,⟨v,a.corner,rfl⟩,tr l _⟩

def JoinedAt (D : Design Q s) (M : Sheet u h Q → Motion) (l t : Frame u h Q) (v : XY) :=
  FramePin l t v ∧ convexHull ℝ (sheetArea M (.inl l)) ∩ convexHull ℝ (sheetArea M (.inl t)) =
    {read u v + D.pos (owner l)}

theorem JoinedAt.symm (a : JoinedAt D M l t v) : JoinedAt D M t l v :=
  ⟨a.1.symm,by rw [Set.inter_comm,a.2,a.1.owners]⟩

theorem FramePin.exact_inter (a : FramePin l t v) (tr : Transport D M)
    (k : ∀ x, x ∈ convexHull ℝ (sheetArea M (.inl l)) →
      x ∈ convexHull ℝ (sheetArea M (.inl t)) → x = read u v + D.pos (owner l)) :
    JoinedAt D M l t v := by
  refine ⟨a,Set.Subset.antisymm (fun x e => k x e.1 e.2) ?_⟩
  exact Set.singleton_subset_iff.mpr ⟨a.hull tr,by rw [a.owners]; exact a.symm.hull tr⟩

theorem JoinedAt.apart (a : JoinedAt D M l t v) :
    Apart (sheetArea M (.inl l)) (sheetArea M (.inl t)) := by
  apply (separation_iff _ _).mp
  rw [Set.disjoint_iff_inter_eq_empty,← interior_inter,a.2,interior_singleton]

end VertexDecision.Universal.Distance
