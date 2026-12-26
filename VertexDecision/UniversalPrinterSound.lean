import VertexDecision.UniversalPrinterIndex

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board
open VertexDecision.Scan

namespace VertexDecision.Universal.Printer
open VertexDecision.Universal.Lattice Lattice.Time Trace Trace.Build Wire
open VertexDecision.Array (Equation)
noncomputable section
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word} {u : A → ℤ}
  {hu : ∀ x, 0 < u x} {i j n m : A → ℕ} {x y : A → XY}
  {Q : ∀ x, Fin (m x) → Equation (Fin (n x))}

open Relation
namespace PrintOrder
variable {F : Type} [Fintype F] [DecidableEq F] {D : Board F} (p : PrintOrder D)

theorem corners (i : F) : p.data.D.corners (p.rank i) = D.corners i := by
  change D.corners (p.rank.symm (p.rank i)) = _
  rw [Equiv.symm_apply_apply]

theorem hasPin (q : Pin F) (h : q ∈ D.pins) :
    q.map p.rank ∈ p.data.D.pins :=
  List.mem_map_of_mem (p.pin_eq.mem_iff.mpr h)

theorem hasWeld (q : F × F) (h : q ∈ D.welds) :
    (p.rank q.1,p.rank q.2) ∈ p.data.D.welds :=
  List.mem_map_of_mem (f:=Prod.map p.rank p.rank) (p.weld_eq.mem_iff.mpr h)

theorem transfer {N : Fin p.data.n → Motion} (h : p.data.D.rigid N) :
    D.rigid (N ∘ p.rank) := by
  refine ⟨⟨fun q k => h.1.1 _ (p.hasPin q k),?_⟩,fun q k => h.2 _ (p.hasWeld q k)⟩
  intro i j ne
  have e := h.1.2 _ _ (p.rank.injective.ne ne)
  rw [p.corners,p.corners] at e
  exact e

theorem forward {M : F → Motion} (h : D.rigid M) :
    p.data.D.rigid (M ∘ p.rank.symm) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro q k
    obtain ⟨b,v,rfl⟩ := List.mem_map.mp k
    change (M (p.rank.symm (p.rank b.src))).go (realPt b.left) =
      (M (p.rank.symm (p.rank b.dst))).go (realPt b.right)
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact h.1.1 b (p.pin_eq.mem_iff.mp v)
  · intro i j ne
    exact h.1.2 _ _ (p.rank.symm.injective.ne ne)
  intro q k
  obtain ⟨b,v,rfl⟩ := List.mem_map.mp k
  change (M (p.rank.symm (p.rank b.1))).u = (M (p.rank.symm (p.rank b.2))).u ∧
    (M (p.rank.symm (p.rank b.1))).v = (M (p.rank.symm (p.rank b.2))).v
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact h.2 b (p.weld_eq.mem_iff.mp v)

theorem adj {i j : F} (h : D.adj i j) : p.data.D.adj (p.rank i) (p.rank j) := by
  obtain ⟨q,k,e⟩ := h
  refine ⟨_,p.hasPin q k,?_⟩
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨rfl,rfl⟩

theorem connected {a : F} (h : ∀ i, ReflTransGen D.adj a i) :
    ∀ i, ReflTransGen p.data.D.adj (p.rank a) i := by
  intro i
  obtain ⟨j,rfl⟩ := p.rank.surjective i
  induction h j with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (p.adj e)

theorem tree {a : F} (h : ∀ i, ReflTransGen D.adj a i)
    (size : D.pins.length + 1 = Fintype.card F) : p.data.D.graph.Tree := by
  apply Board.tree (p.connected h)
  rw [Fintype.card_fin]
  apply Eq.trans _ p.size.symm
  change (p.pins.map (Pin.map p.rank)).length + 1 = _
  rw [List.length_map,p.pin_eq.length_eq,size]

end PrintOrder

end
end VertexDecision.Universal.Printer
