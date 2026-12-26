import VertexDecision.UniversalRoute

noncomputable section
namespace VertexDecision.Universal.Lattice.Route
open Flare Trace Trace.Build Relation
open VertexDecision.Array (Equation)
open VertexDecision.Array.Spine (Body)

variable {F : Type} {D : Board F} {n m : ℕ} {Q : Fin m → Equation (Fin n)}
    {u : ℤ} {hu : 0 < u} (r : Route D u hu Q)

def root (r : Route D u hu Q) (v : Node) : F ⊕ Parts Q := .inl (r.hubAt v)

def embed (p : Address Q) : Embedded (blockAt u hu p) r.board
    (r.root p.val.port.slot.left) (r.root p.val.port.slot.right) where
  port := (insertAt p).trans ⟨Sum.inr,fun _ _ e => Sum.inr.inj e⟩
  keep _ _ k := k
  link v h := r.new.pins (v.map (insertAt p))
    (List.mem_flatMap.mpr ⟨p,jobs_all p,List.mem_map_of_mem h⟩)
  stiff v h := .inl (r.new.welds (insertAt p v.1,insertAt p v.2)
    (List.mem_flatMap.mpr ⟨p,jobs_all p,List.mem_map_of_mem
      (f:=fun w => (insertAt p w.1,insertAt p w.2)) h⟩))
  source i h := by
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp h
    exact r.path ⟨p,.inl k⟩
  target i h := by
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp h
    exact r.path ⟨p,.inr k⟩

def plan (small : 10^9 ≤ u) : Plan r.board (unit u) (rate u) Q :=
  Supplied.plan (r:=r.root) (hu:=hu) small (fun p => ⟨r.embed p⟩)

theorem conn (small : 10^9 ≤ u) :
    ∀ i, ReflTransGen r.board.adj (r.root (.main 0 0)) i := by
  apply assembled (r:=r.root) small r.embed
  rintro (i|j)
  · obtain ⟨v,w,e⟩ := r.all i
    exact .inl ⟨v,w,r.old.joined e⟩
  exact .inr ⟨j,rfl⟩

theorem pins : r.board.pins.length = D.pins.length +
    (layoutData u hu Q).pins.length + Fintype.card (LeadsOf u hu Q) := by
  simp [board,faces,Nat.add_assoc]

theorem tree [Fintype F] (small : 10^9 ≤ u)
    (size : D.pins.length + Fintype.card (Body (n+3*m)) = Fintype.card F) :
    r.board.graph.Tree := by
  apply Board.tree (r.conn small)
  rw [r.pins,Fintype.card_sum]
  have h := lead_count u hu Q
  omega

theorem source {V : Type} [Fintype V] [RealSystem.Enumeration V] {t : ETR.Formula V}
    (r : Route D u hu (Reduction.generate t).equations)
    (small : 10^9 ≤ u) {M : (F ⊕ Parts (Reduction.generate t).equations) → Motion}
    (h : r.board.rigid M) : ∃ x, t.eval x :=
  (r.plan small).source h

end VertexDecision.Universal.Lattice.Route
