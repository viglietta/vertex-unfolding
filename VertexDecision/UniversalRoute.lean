import VertexDecision.UniversalBalance
import VertexDecision.UniversalReachKit

noncomputable section
namespace VertexDecision.Universal
open Flare Trace Trace.Build Relation
open VertexDecision.Array (Equation)
open VertexDecision.Array.Spine (Body)
open scoped Classical

variable {F I : Type} {D : Board F}

def Board.graph (D : Board F) : Cap.Links F (Fin D.pins.length) :=
  ⟨fun k => (D.pins.get k).src,fun k => (D.pins.get k).dst⟩

theorem Board.tree [Fintype F] {a : F} (conn : ∀ i, ReflTransGen D.adj a i)
    (size : D.pins.length+1 = Fintype.card F) : D.graph.Tree := by
  have reach (i : F) : ReflTransGen D.graph.Adj a i := by
    induction conn i with
    | refl => exact .refl
    | tail _ edge ih =>
      obtain ⟨p,h,e⟩ := edge
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp h
      exact ih.tail ⟨k,e⟩
  exact D.graph.tree (fun i j => (D.graph.reverse (reach i)).trans (reach j))
    (by rw [Fintype.card_fin,size])

structure Includes (D : Board F) (E : Board I) (f : I → F) : Prop where
  pins : ∀ p ∈ E.pins, p.map f ∈ D.pins
  welds : ∀ p ∈ E.welds, (f p.1,f p.2) ∈ D.welds

theorem Includes.joined {E : Board I} {f : I → F} (e : Includes D E f)
    {i j : I} (h : E.joined i j) : D.joined (f i) (f j) := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ a b => exact .trans _ _ _ a b
  | rel a b w =>
    obtain ⟨⟨p,k⟩,l⟩ := w
    refine .rel _ _ ⟨⟨p,e.pins _ k⟩,?_⟩
    exact l.imp (e.welds _) (e.welds _)

namespace Lattice

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {hu : 0 < u}

abbrev Leads (u : ℤ) (hu : 0 < u) (p : Address Q) :=
  Fin (blockAt u hu p).first.length ⊕ Fin (blockAt u hu p).last.length

abbrev LeadsOf (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :=
  Σ p : Address Q, Leads u hu p

def endpiece (l : LeadsOf u hu Q) : Parts Q :=
  ⟨l.1,Sum.elim (blockAt u hu l.1).first.get (blockAt u hu l.1).last.get l.2⟩

def owner (l : LeadsOf u hu Q) : Node :=
  Sum.elim (fun _ => l.1.val.port.slot.left) (fun _ => l.1.val.port.slot.right) l.2

theorem lead_count (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    (layoutData u hu Q).pins.length + Fintype.card (LeadsOf u hu Q) + 1 =
      Fintype.card (Parts Q) + Fintype.card (Body (n+3*m)) := by
  simpa only [LeadsOf,Leads,Fintype.card_sigma,Fintype.card_sum,Fintype.card_fin,terminals]
    using balance u hu Q

structure Route (D : Board F) (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) where
  hubAt : Node → F
  base : LeadsOf u hu Q → F
  site : LeadsOf u hu Q → XY
  feed : ∀ l, D.joined (base l) (hubAt (owner l))
  all : ∀ i, ∃ v : Node, v.used (n+3*m) ∧ D.joined i (hubAt v)

namespace Route
variable (r : Route D u hu Q)

def pin (l : LeadsOf u hu Q) : Pin (F ⊕ Parts Q) :=
  ⟨.inl (r.base l),.inr (endpiece l),r.site l,r.site l⟩

def board (r : Route D u hu Q) : Board (F ⊕ Parts Q) where
  corners := Sum.elim D.corners (layoutData u hu Q).corners
  pins := (D.pins.map (Pin.map Sum.inl) ++ (layoutData u hu Q).pins.map (Pin.map Sum.inr)) ++
    (faces (LeadsOf u hu Q)).map r.pin
  welds := (D.welds.map (Prod.map Sum.inl Sum.inl) ++
    (layoutData u hu Q).welds.map (Prod.map Sum.inr Sum.inr)) ++
    (faces (LeadsOf u hu Q)).map fun l => (.inl (r.base l),.inr (endpiece l))

theorem old : Includes r.board D Sum.inl :=
  ⟨fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h)),
    fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h))⟩

theorem new : Includes r.board (layoutData u hu Q) Sum.inr :=
  ⟨fun _ h => List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h)),
    fun _ h => List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))⟩

theorem path (l : LeadsOf u hu Q) :
    r.board.joined (.inr (endpiece l)) (.inl (r.hubAt (owner l))) := by
  have h : l ∈ faces (LeadsOf u hu Q) := by simp [faces]
  have t : r.board.seam (.inl (r.base l)) (.inr (endpiece l)) := by
    exact ⟨⟨r.site l,List.mem_append_right _ (List.mem_map_of_mem (f:=r.pin) h)⟩,
      .inl (List.mem_append_right _ (List.mem_map_of_mem (f:=fun l => ((Sum.inl (r.base l) : F ⊕ Parts Q),(Sum.inr (endpiece l) : F ⊕ Parts Q))) h))⟩
  exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (EqvGen.rel _ _ t)) (r.old.joined (r.feed l))

end Route
end Lattice
end VertexDecision.Universal
