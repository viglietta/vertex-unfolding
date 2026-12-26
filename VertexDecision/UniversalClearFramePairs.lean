import VertexDecision.UniversalClearFrameSharp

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

variable {l t : Frame u h Q}

theorem Transport.start_joint (tr : Transport D M) (v : Block Q) (e : Rail u h Q)
    (a : Block.cell v = Rail.start e) :
    JoinedAt D M (Block.face u h v) (Rail.face e) (Rail.tip e false) := by
  have f : FramePin (Block.face u h v) (Rail.face e) (Rail.tip e false) :=
    .inl (Rail.from_pin e a)
  apply f.exact_inter tr
  have d := tr.diamond v
  have w := tr.rail e
  rw [a] at d
  rw [← f.owners] at w
  exact fun _ hx hy => sharp_corner h (Rail.adj e) d w hx hy

theorem Transport.stop_joint (tr : Transport D M) (v : Block Q) (e : Rail u h Q)
    (a : Block.cell v = Rail.stop e) :
    JoinedAt D M (Block.face u h v) (Rail.face e) (Rail.tip e true) := by
  have f : FramePin (Block.face u h v) (Rail.face e) (Rail.tip e true) :=
    .inr (Rail.to_pin e a)
  apply f.exact_inter tr
  have d := tr.diamond v
  have w := tr.rail e
  rw [a] at d
  rw [← f.owners,add_comm (Rail.start e)] at w
  exact fun _ hx hy => sharp_corner h (Trunk.back (Rail.adj e)) d w hx hy

theorem Transport.mixed (tr : Transport D M) (b : Bounded D (1/100)) (v : Block Q) (e : Rail u h Q) :
    Wide M (Block.face u h v) (Rail.face e) ∨
      ∃ p, JoinedAt D M (Block.face u h v) (Rail.face e) p := by
  by_cases a : Block.cell v = Rail.start e
  · exact .inr ⟨_,tr.start_joint v e a⟩
  by_cases k : Block.cell v = Rail.stop e
  · exact .inr ⟨_,tr.stop_joint v e k⟩
  exact .inl (tr.other_rail b v e a k)

theorem Transport.frame_pairs (tr : Transport D M) (b : Bounded D (1/100)) (ne : l ≠ t) :
    Wide M l t ∨ ∃ p, JoinedAt D M l t p := by
  rcases frame_cases l with ⟨v,rfl⟩|⟨e,rfl⟩ <;>
    rcases frame_cases t with ⟨w,rfl⟩|⟨f,rfl⟩
  · exact .inl (tr.blocks_apart b v w ne)
  · exact tr.mixed b v f
  · rcases tr.mixed b w e with a|⟨p,a⟩
    · exact .inl a.symm
    exact .inr ⟨p,a.symm⟩
  exact .inl (tr.rails_apart b e f ne)

theorem Transport.apart (tr : Transport D M) (b : Bounded D (1/100)) (ne : l ≠ t) :
    Apart (sheetArea M (.inl l)) (sheetArea M (.inl t)) := by
  rcases tr.frame_pairs b ne with a|⟨p,a⟩
  · exact (separation_iff _ _).mp (a.clear.mono interior_subset interior_subset)
  exact a.apart

theorem Transport.pinned (tr : Transport D M) (b : Bounded D (1/100)) {p : XY}
    (a : FramePin l t p) : JoinedAt D M l t p := by
  have ne : l ≠ t := by
    rcases a with a|a
    · exact Outlet.no_loop _ a
    exact Ne.symm (Outlet.no_loop _ a)
  have meet : read u p + D.pos (owner l) ∈
      convexHull ℝ (sheetArea M (.inl l)) ∩ convexHull ℝ (sheetArea M (.inl t)) :=
    ⟨a.hull tr,by rw [a.owners]; exact a.symm.hull tr⟩
  rcases tr.frame_pairs b ne with k|⟨p',k⟩
  · exact (Set.disjoint_left.mp k.clear meet.1 meet.2).elim
  rw [k.2,Set.mem_singleton_iff] at meet
  exact ⟨a,by rw [k.2,meet]⟩

theorem Transport.unpinned (tr : Transport D M) (b : Bounded D (1/100))
    (ne : l ≠ t) (none : ∀ p, ¬FramePin l t p) : Wide M l t := by
  rcases tr.frame_pairs b ne with k|⟨p,k⟩
  · exact k
  exact (none p k.1).elim

end VertexDecision.Universal.Distance
