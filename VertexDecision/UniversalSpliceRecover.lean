import VertexDecision.UniversalSplicePins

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

namespace Reading
variable (h : Reading s root t c big f X Y)
include h

theorem localArea (w : Weld D) (p : Stock.Piece d) (x : V2)
    (k : x ∈ (s.localPos X Y w p).view '' Stock.shown L d p) :
    s.size w • x ∈ convexHull ℝ
      (f (copy flip w p) '' Lock.Plate.corners ((s.full root t c big d).list (copy flip w p))) := by
  obtain ⟨z,hz,rfl⟩ := k
  rcases p with b|j
  · change s.size w • (s.chart X w b).view z ∈ _
    rw [s.endPlaced]
    apply h.inside
    apply s.ends
    cases b <;> exact hz
  apply subset_convexHull
  refine ⟨z,?_,h.extra w j _ hz⟩
  rw [Stock.shown_eq] at hz
  exact hz

theorem positions (w : Weld D) : Stock.positions L d (s.localPos X Y w) := by
  constructor
  · intro p q ne
    apply thin (s.good w) (h.localArea w p) (h.localArea w q)
    exact h.placement.2.1 _ _ ((copy_inj a t flip w).ne ne)
  rintro (_|⟨j,i⟩)
  · have z : real2 (0,0) = 0 := by ext <;> simp [real2]
    rw [Stock.outgoing,Stock.incoming,z]
    exact h.origin w
  exact h.branchPin w j i

theorem tight (w : Weld D) (i j : Bool) :
    |matrix (X (main flip w true)) i j - matrix (X (main flip w false)) i j| ≤
      RealSystem.Distance.accuracy (d+3) := by
  have k := (Stock.coupling big (h.positions w)).close
  exact common_frame _ _ (s.frame w) (r.old (main flip w false) (anchor a w))
    (r.old (main flip w true) (anchor a w)) (s.size w) _ k i j

theorem recover {start : F} {k l : ℕ}
    (small : D.Small l) (arity : ∀ z, (D.corners z).length ≤ k)
    (conn : ∀ z, Relation.ReflTransGen D.adj start z)
    (length : D.limit k l ≤ d+3) : ∃ M, D.rigid M := by
  apply Board.close small arity conn length h.layout
  intro p hp i j
  obtain ⟨w,rfl⟩ := List.mem_iff_get.mp hp
  rw [Seating.boardPos,Seating.boardPos,convert_matrix,convert_matrix]
  have u := h.tight w i j
  cases g : flip w
  · simpa [main,g] using u
  rw [abs_sub_comm]
  simpa [main,g] using u

end Reading

theorem Seating.extract (h : (s.full root t c big d).Placed f)
    {start : F} {k l : ℕ} (small : D.Small l) (arity : ∀ z, (D.corners z).length ≤ k)
    (conn : ∀ z, Relation.ReflTransGen D.adj start z)
    (length : D.limit k l ≤ d+3) : ∃ M, D.rigid M := by
  obtain ⟨_,_,b⟩ := reading h
  exact b.recover small arity conn length

end VertexDecision.Universal.Decor
