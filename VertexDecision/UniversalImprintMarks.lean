import VertexDecision.UniversalImprintApart

noncomputable section
namespace VertexDecision.Universal.Imprint
open Flare Tilt Branches Ten Ten.World UniversalWrite
open Decor (Seating Rims Weld Sound main)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {F : Type} {D : Board F} {flip : Weld D → Bool} {d : ℕ}
    {r : Rims flip} {a : Sound D} {L : ℚ} {α : ℕ → Turn}

open Cap Filter _root_.Topology
variable {g : F → V2 → V2} {s : Seating r a L} {σ : F → Stage}

theorem frees (m : Base r g σ) (h : Opening.Decorated d L α) (v : Fringe s d α g)
    (i k : Decor.Face D d) (ne : i ≠ k) (gap : ¬ (Decor.graph d flip).Adj i k) :
    clears (patch s d α g i) (patch s d α g k) (carry flip σ d i) (carry flip σ d k) := by
  rcases i with u|⟨w,j,i⟩ <;> rcases k with y|⟨z,b,k⟩
  · apply m.clear u y (fun e => ne (congrArg _ e))
    rintro ⟨p,e,f⟩
    obtain ⟨l,rfl⟩ := List.mem_iff_get.mp e
    exact gap ⟨.inl l,f.imp
      (fun p => ⟨congrArg Sum.inl p.1,congrArg Sum.inl p.2⟩)
      (fun p => ⟨congrArg Sum.inl p.1,congrArg Sum.inl p.2⟩)⟩
  · have q := separated m h v z b k u (by
      rintro ⟨l,t⟩
      exact gap ⟨l,t.symm⟩)
    exact unchanged (core_finite _ _ _) (row_finite _ _ _ _ _ _ _) q.symm
  · exact unchanged (row_finite _ _ _ _ _ _ _) (core_finite _ _ _) (separated m h v w j i y gap)
  exact unchanged (row_finite _ _ _ _ _ _ _) (row_finite _ _ _ _ _ _ _)
    (distinct m h v w z j b i k (fun e => ne (congrArg _ e)) gap)

variable [Fintype F] [Nonempty F] {root : F} {t : D.graph.Tree}
    {c : Exclusive.Clear D.pins} {big : 40000 ≤ L}

abbrev printed (s : Seating r a L) (root : F) (t : D.graph.Tree)
    (c : Exclusive.Clear D.pins) (big : 40000 ≤ L) (d : ℕ) :=
  (s.full root t c big d).pins.reorient (bit s d)

theorem marked (s : Seating r a L) (d : ℕ) (α : ℕ → Turn) (g : F → V2 → V2)
    (root : F) (t : D.graph.Tree) (c : Exclusive.Clear D.pins) (big : 40000 ≤ L)
    (i : Decor.Face D d) :
    let A := s.full root t c big d
    (printed s root t c big d).marks (flagAt A (layout s d α g)) i = patch s d α g i := by
  intro A
  have e : (printed s root t c big d).marks (flagAt A (layout s d α g)) i =
      layout s d α g i '' Lock.Plate.corners (A.list i) := by
    ext y
    constructor
    · rintro ⟨⟨k,x⟩,q,rfl⟩
      change k = i at q
      subst k
      exact ⟨_,x.property,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨⟨i,x,hx⟩,rfl,rfl⟩
  rw [e]
  rcases i with i|⟨w,j,i⟩
  · rfl
  exact row_corners s d α g w j i

end VertexDecision.Universal.Imprint
