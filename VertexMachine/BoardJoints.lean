import VertexDecision.AtlasFlagIds
import VertexMachine.BoardPieces

open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Array VertexDecision.Trace VertexDecision.Trace.Build VertexDecision.Scan

namespace VertexMachine.Board
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384

variable {A B : Type} {w : A → Word} {n m : A → ℕ} {u : B → Word}

open scoped Classical

def rel {L : ℕ} {v : Node} (x : Pad L designs v) := delta v x.val

theorem rel_inj {L : ℕ} {v : Node} : Function.Injective (rel (L:=L) (v:=v)) :=
  fun _ _ h => pad_inj (congrArg relativeCode h)

theorem rel_base (L : ℕ) (v : Node) : rel (Trace.base L designs v) = (1,0) := by
  change delta v (Trace.start _) = _
  simp [delta,Trace.start]

theorem rel_small {v : A → Node} {b : ∀ x, Pad (n x) designs (v x)}
    (h : Fast w (fun x => padCode (b x))) : Small w (fun x => rel (b x)) := by
  have a : Small w (fun x => (addr (b x)).1) := byPairs (left h)
  have d : Small w (fun x => (addr (b x)).2) := byPairs (right h)
  refine ((a.prod d).map (fun t => ((t.1.val:ℤ)-18000,(t.2.val:ℤ)-18000))).change fun x => ?_
  have bound := carrier_size (b x).property
  simp only [rel,delta,Trace.addr,near,abs_lt] at bound ⊢
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

def adj (a b : Pt) := decide (|a.1-b.1|+|a.2-b.2|=(1:ℤ))

def localEdges (l : List Pt) : State Pt Unit := l.flatMap fun a =>
  (l.filter (adj a)).map fun b => ⟨a,b,()⟩

theorem adj_rel {L : ℕ} {v : Node} (a b : Pad L designs v) :
    adj (rel a) (rel b) = adjacent a b := by
  simp [adj,Trace.adjacent,rel,delta]

theorem edges_rel {L : ℕ} {v : Node} (l : List (Pad L designs v)) :
    localEdges (l.map rel) = (neighbors l).map (Atlas.rekey rel id) := by
  simp only [localEdges,Trace.neighbors,List.flatMap_map,List.map_flatMap,List.filter_map,
    List.map_map,Function.comp_def,adj_rel,Atlas.rekey,id_eq]

def localParent (l : List Pt) (x : Pt) := (record (1,0) () (localEdges l) l.length x).2.1

theorem parent_rel {L : ℕ} {v : Node} (l : List (Pad L designs v)) (x : Edge L designs v) :
    localParent (l.map rel) (rel x.val) =
      rel ((latticeTree (Trace.base _ _ _) l).left x) := by
  rw [localParent,edges_rel,List.length_map,← rel_base L v,record,
    Atlas.search_rekey rel id rel_inj,Atlas.read_rekey rel id rel_inj]
  rfl

def localPads (S : Set Pt) := (square 0 18000).filter (fun x => decide (x ∈ expand S))

def catalog (L : ℕ) (v : Node) := outline (kind v) (window L v)

theorem localPads_eq (L : ℕ) (v : Node) :
    localPads (catalog L v) = (squares L v).data.map rel :=
  by
    simp only [localPads,catalog,squares]
    exact (cellsShift L v 18000).symm

theorem parent_eq {L : ℕ} {v : Node} (x : Edge L designs v) :
    localParent (localPads (catalog L v)) (rel x.val) = rel ((joints L designs v).left x) := by
  rw [localPads_eq,Trace.joints_eq]
  simp only [squares]
  exact parent_rel (Trace.cells L designs v 18000) x

def localLink (S : Set Pt) (x y : Pt) : Bool :=
  (localPads S).any fun z =>
    let p := localParent (localPads S) z
    decide (z ≠ (1,0) ∧ ((p=x ∧ z=y) ∨ (z=x ∧ p=y)))

def centered (v : Node) (x : Pt) := x + anchor (v.origin 160)

theorem delta_centered (v : Node) (x : Pt) : delta v (centered v x) = x := by
  simp [delta,centered]

theorem centered_delta (v : Node) (x : Pt) : centered v (delta v x) = x := by
  simp [delta,centered]

theorem rel_eq {L : ℕ} {v : Node} (x : Pad L designs v) (y : Pt) :
    rel x = delta v y ↔ x.val = y := by simp [rel,delta]

theorem localLink_eq (L : ℕ) (v : Node) (x y : Pt) :
    localLink (catalog L v) (delta v x) (delta v y) = Build.linked L v x y := by
  apply Bool.eq_iff_iff.mpr
  unfold localLink Build.linked
  rw [localPads_eq,List.any_map]
  simp only [List.any_eq_true,Function.comp_apply,decide_eq_true_eq,(squares L v).all,
    (office v L).all,true_and,←localPads_eq,←rel_base L v,ne_eq,rel_inj.eq_iff]
  constructor
  · rintro ⟨z,h,e⟩
    let t : Edge L designs v := ⟨z,h⟩
    rw [show localParent _ (rel z) = rel ((joints L designs v).left t) from parent_eq t] at e
    simp only [rel_eq] at e
    refine ⟨t,?_⟩
    rw [show (joints L designs v).right t = z from by rw [Trace.joints_eq]; rfl]
    exact e
  · rintro ⟨t,e⟩
    rw [show (joints L designs v).right t = t.val from by rw [Trace.joints_eq]; rfl] at e
    refine ⟨t.val,t.property,?_⟩
    rw [parent_eq]
    simp only [rel_eq]
    exact e

end
end VertexMachine.Board
