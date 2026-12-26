import VertexDecision.UniversalSpliceSeats

noncomputable section
namespace VertexDecision.Universal.Decor
open Flare Trace.Build Ten.World Tilt
open Lock.Plate (Perimeter)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {F : Type} {D : Board F} {flip : Weld D → Bool} {d : ℕ}
    {r : Rims flip} {a : Sound D} {L : ℚ}
variable [Fintype F] {s : Seating r a L} {root : F} {t : D.graph.Tree}
    {c : Exclusive.Clear D.pins} {big : 40000 ≤ L} {f : Face D d → V2 → V2}
    {X : F → Pose} {Y : Branch D d → Pose}

structure Reading (s : Seating r a L) (root : F) (t : D.graph.Tree)
    (c : Exclusive.Clear D.pins) (big : 40000 ≤ L) (f : Face D d → V2 → V2)
    (X : F → Pose) (Y : Branch D d → Pose) : Prop where
  placement : (s.full root t c big d).Placed f
  source : ∀ i, ∀ x ∈ Lock.Plate.corners (r.rim i), f (.inl i) x = (X i).view x
  extra : ∀ w j, ∀ x ∈ Stock.shown L d (.inr j),
    f (.inr (w,j)) x = s.size w • (Y (w,j)).view x

theorem reading (k : (s.full root t c big d).Placed f) :
    ∃ X Y, Reading s root t c big f X Y := by
  have h (i : F) : ∃ Z : Pose, ∀ x ∈ Lock.Plate.corners (r.rim i), f (.inl i) x = Z.view x := by
    have a : Lock.Rigid (Lock.Plate.corners (r.rim i)) (f (.inl i)) := by
      intro x hx y hy
      exact (k.1 (.inl i) x hx y hy).trans (one_mul _)
    obtain ⟨Z,e⟩ := extend (r.rich i) a
    exact ⟨Z,fun x hx => (e x hx).symm⟩
  have g (i : Branch D d) : ∃ Z : Pose, ∀ x ∈ Stock.shown L d (.inr i.2),
      f (.inr i) x = s.size i.1 • Z.view x := by
    rw [Stock.shown_eq]
    exact onScale (Stock.rich big d (.inr i.2)) (s.good _) (k.1 (.inr i))
  choose U u using h
  choose V v using g
  exact ⟨U,V,k,u,fun w j => v (w,j)⟩

namespace Reading
variable (h : Reading s root t c big f X Y)
include h

theorem oldPin (p : Pin F) (u : p ∈ D.pins) :
    (X p.src).view (r.old p.src p.left) = (X p.dst).view (r.old p.dst p.right) := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp u
  obtain ⟨l,b⟩ := r.prior _ (List.get_mem _ i)
  rw [← h.source _ _ l,← h.source _ _ b]
  exact h.placement.2.2 (.inl i)

theorem inside (i : F) {z : V2} (p : z ∈ convexHull ℝ (Lock.Plate.corners (r.rim i))) :
    (X i).view z ∈ convexHull ℝ (f (.inl i) '' Lock.Plate.corners (r.rim i)) := by
  rw [Set.image_congr (show Set.EqOn (f (.inl i)) (X i).view (Lock.Plate.corners (r.rim i))
      from fun _ hx => h.source _ _ hx),StrictTree.move_hull (Stock.rigid _)]
  exact Set.mem_image_of_mem _ p

theorem core (i : F) (x : V2) (u : x ∈ placed (s.boardPos X i) (D.corners i)) :
    s.unit • x ∈ convexHull ℝ (f (.inl i) '' Lock.Plate.corners (r.rim i)) := by
  obtain ⟨p,hp,rfl⟩ := u
  rw [s.body]
  exact h.inside _ (s.core i p hp)

theorem layout : D.layout (s.boardPos X) := by
  constructor
  · intro p hp
    have k := h.oldPin p hp
    rw [← s.body,← s.body] at k
    exact smul_right_injective _ s.pos.ne' k
  intro i j u
  apply thin s.pos (h.core i) (h.core j)
  exact h.placement.2.1 (.inl i) (.inl j) (fun e => u (Sum.inl.inj e))

end Reading

end VertexDecision.Universal.Decor
