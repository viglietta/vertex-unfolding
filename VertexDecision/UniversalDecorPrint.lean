import VertexDecision.UniversalDecorWired
import VertexDecision.UniversalReferenceMachine

noncomputable section
namespace VertexDecision.Universal.Decor
open Flare Cap Relation
open Trace.Build
open VertexDecision.Array (Equation)
open scoped Classical

variable {F G : Type} {D : Board F} {m n : ℕ} {u : ℤ} {h : 0 < u}
    {Q : Fin n → Equation (Fin m)} {d : ℕ}

open Printer
open Bloom.Search.Binary.Gen Complexity
open VertexDecision.Universal.Lattice.Time.SourceTable (pos)

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 230000

theorem ordered (h : 0 < u) (Q : Fin n → Equation (Fin m)) :
    Aligned (Printer.order u h Q).pins (Printer.order u h Q).welds := by
  have f : Aligned (frameOrder u h Q).pins (frameOrder u h Q).welds :=
    Aligned.full _ (fun p k => Outlet.same p ((frameOrder u h Q).pin_eq.mem_iff.mp k))
  have s : Aligned (sortedParts u h Q).pins (sortedParts u h Q).welds :=
    Aligned.packet (Lattice.pinset u h) (Lattice.seamset u h) (fun p =>
      (station h p.val.port.slot p.val.port.num p.val.dev).push (Lattice.insertAt p)) _
  apply ((f.push Sum.inl).append (s.push Sum.inr)).append
  refine Aligned.full (finalPins u h Q) ?_
  intro p hp
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
  rfl

theorem ranked [Fintype F] [DecidableEq F] (p : PrintOrder D) (a : Aligned p.pins p.welds) :
    Sound p.data.D := a.push p.rank

theorem printed (x : Word) : Sound (supply x).D :=
  ranked (sourceOrder x) (ordered (pos x) (Lattice.Time.SourceTable.grid x).equations)

theorem reordered [Fintype F] [DecidableEq F] (p : PrintOrder D) (c : Exclusive.Clear D.pins) :
    Exclusive.Clear p.data.D.pins := by
  have v : (Exclusive.slots p.pins).Perm (Exclusive.slots D.pins) :=
    p.pin_eq.flatMap_right Exclusive.ends
  have k : Exclusive.Clear p.pins := v.symm.nodup c
  exact k.map p.rank.injective

theorem unique_slots (x : Word) : Exclusive.Clear (supply x).D.pins :=
  reordered (sourceOrder x) (Exclusive.clear (pos x) _)

theorem uses_input (x : Word) (flip : Weld (supply x).D → Bool) :
    (∃ v, (Binary.parse x).2.eval v) ↔ ∃ M, (reverseBy flip).rigid M := by
  simp only [rigid_reverse,Printer.exact]

theorem printed_tree (x : Word) (flip : Weld (supply x).D → Bool) : (graph (supply x).height flip).Tree := by
  obtain ⟨i,_⟩ := Printer.reaches x
  exact tree i (printed x) (Printer.tree x) _ _

theorem printed_size (x : Word) :
    Fintype.card (Face (supply x).D (supply x).height) ≤
      (supply x).n * (2 * (supply x).height + 7) := by
  obtain ⟨i,_⟩ := Printer.reaches x
  simpa only [Fintype.card_fin] using count_bound i (printed x) (Printer.tree x) (supply x).height

theorem read_print (x : Word) {flip : Weld (supply x).D → Bool} {U K R : Type} {A : Pins U K R} {C : R → V2} {k : ℝ}
    (a : Mount (reverseBy flip) A C k (supply x).height) (p : A.Paper C) :
    ∃ v, (Binary.parse x).2.eval v := by
  obtain ⟨i,q⟩ := Printer.reaches x
  obtain ⟨M,r⟩ := extract a (supply x).small (supply x).arity q
    ((supply x).exactHeight.ge.trans (Nat.le_add_right _ 3)) p
  exact Printer.sound x r

end VertexDecision.Universal.Decor
