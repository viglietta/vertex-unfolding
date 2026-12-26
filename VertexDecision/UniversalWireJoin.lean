import VertexDecision.UniversalWireBoard

noncomputable section
namespace VertexDecision.Universal.Wire
open Trace Trace.Build Relation
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (LeadsOf Parts)
open scoped Classical

variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {hu : 0 < u}

def center (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) (v : Node) :
    Frame u hu Q := .inl (Trunk.hubAt (n+3*m) v)

theorem trunk (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    Includes (frame u hu Q) (backbone u Q) Sum.inl :=
  ⟨fun _ h => List.mem_append_left _ (List.mem_map_of_mem h),
   fun _ h => List.mem_append_left _ (List.mem_map_of_mem h)⟩

theorem direct (t : Extra u hu Q) :
    (frame u hu Q).joined (tie u hu t).dst (tie u hu t).src := by
  have h : t ∈ faces (Extra u hu Q) := by simp [faces]
  have k : tie u hu t ∈ (frame u hu Q).pins := List.mem_append_right _ (List.mem_map_of_mem h)
  have l : ((tie u hu t).src,(tie u hu t).dst) ∈ (frame u hu Q).welds :=
    List.mem_append_right _ (List.mem_map_of_mem (f:=fun v =>
      ((tie u hu v).src,(tie u hu v).dst)) h)
  refine .symm _ _ (.rel _ _ ⟨⟨(tie u hu t).left,?_⟩,.inl l⟩)
  rcases t with ⟨s,_|_⟩|l <;> exact k

theorem line (u : ℤ) (hu : 0 < u) (s : Site Q) :
    (frame u hu Q).joined (link u hu s) (center u hu Q s.1.port.owns) ∧
    (frame u hu Q).joined (tile u hu s) (center u hu Q s.1.port.owns) := by
  induction s using WellFounded.induction (measure (fun t : Site Q => t.2.val)).wf with
  | h s ih =>
    have enter : (frame u hu Q).joined (support u hu s) (center u hu Q s.1.port.owns) := by
      rw [support]
      split
      · exact (trunk u hu Q).joined (Trunk.tap_joined _ _ s.1)
      next h => exact (ih (up s h) (desc h)).2
    have k : (frame u hu Q).joined (link u hu s) (center u hu Q s.1.port.owns) :=
      .trans _ _ _ (direct (.inl (s,false) : Extra u hu Q)) enter
    exact ⟨k,.trans _ _ _ (direct (.inl (s,true) : Extra u hu Q)) k⟩

theorem feed (l : LeadsOf u hu Q) :
    (frame u hu Q).joined (tail l) (center u hu Q (Lattice.owner l)) := by
  rw [← owns]
  exact .trans _ _ _ (direct (.inr l : Extra u hu Q)) (line u hu (mouth l)).2

theorem coverage (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) (i : Frame u hu Q) :
    ∃ v : Node, v.used (n+3*m) ∧ (frame u hu Q).joined i (center u hu Q v) := by
  rcases i with a|⟨s,_|_⟩|l
  · obtain ⟨v,used,k⟩ := Trunk.all u (Trunk.mouths Q) a
    exact ⟨v,used,(trunk u hu Q).joined k⟩
  · exact ⟨_,Port.support s.1.use,(line u hu s).1⟩
  · exact ⟨_,Port.support s.1.use,(line u hu s).2⟩
  refine ⟨Lattice.owner l,?_,feed l⟩
  rw [← owns]
  exact Port.support (onTap l).use

def route (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    Lattice.Route (frame u hu Q) u hu Q :=
  ⟨center u hu Q,tail,fun l => Trunk.post u (endAt l) (loc (mouth l)),feed,coverage u hu Q⟩

theorem count (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    (frame u hu Q).pins.length + Fintype.card (VertexDecision.Array.Spine.Body (n+3*m)) =
      Fintype.card (Frame u hu Q) := by
  rw [show Fintype.card (Frame u hu Q) = _ from Fintype.card_sum]
  simp only [frame,List.length_append,List.length_map,faces,Finset.length_toList,Finset.card_univ]
  rw [Nat.add_right_comm,backbone,Trunk.balance]

theorem tree (hu : 0 < u) (big : 10^9 ≤ u) (Q : Fin m → Equation (Fin n)) :
    (route u hu Q).board.graph.Tree :=
  (route u hu Q).tree big (count u hu Q)

theorem extract {V : Type} [Fintype V] [RealSystem.Enumeration V] (t : ETR.Formula V)
    (hu : 0 < u) (big : 10^9 ≤ u)
    {M : (Frame u hu (Reduction.generate t).equations ⊕ Lattice.Parts (Reduction.generate t).equations)
        → Motion} (h : (route u hu (Reduction.generate t).equations).board.rigid M) :
    ∃ x, t.eval x := Lattice.Route.source (route u hu _) big h

end VertexDecision.Universal.Wire
