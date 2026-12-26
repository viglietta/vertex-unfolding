import VertexMachine.BoardProfile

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

theorem smallOutline {v : A → Node} (p : Len w n) (q : Fast w (fun x => nodeWord (v x))) :
    Small w (fun x => outline (kind (v x)) (window (n x) (v x))) := by
  have a : Bit w (fun x => (kind (v x)).1) := q.sign.change fun x => by dsimp only; cases v x <;> rfl
  have b : Len w (fun x => (v x).col - (if (kind (v x)).1 then 1 else 0)) := by
    let c : Node → ℕ := fun y => match y with | .main i _ | .aux i _ => i
    have h : Fast w (fun x => numberPair (c (v x)) (v x).row) :=
      q.tail.change fun x => by cases v x <;> rfl
    exact changeNat (left h) fun x => by cases v x <;> simp [Node.col,c,kind]
  have s : Bit w (fun x => (kind (v x)).2) :=
    (eqNat b (Len.const 0)).change fun x => by dsimp only; cases v x <;> simp [Node.col,kind]
  exact (((Small.bit a).prod (Small.bit s)).prod (windowRead p q)).map
    (fun z => outline z.1 z.2)

theorem stampShift (x y c : Pt) : x + anchor c ∈ stamp (y + c) ↔ x ∈ stamp y := by
  simp only [stamp,Set.mem_ofPred_eq,anchor,Prod.fst_add,Prod.snd_add]
  rw [show x.1+4*c.1-4*(y.1+c.1)=x.1-4*y.1 by omega,
      show x.2+4*c.2-4*(y.2+c.2)=x.2-4*y.2 by omega]

theorem carrierShift (L : ℕ) (v : Node) (x : Pt) :
    x ∈ expand (outline (kind v) (window L v)) ↔
      x + anchor (v.origin 160) ∈ carrier L designs v := by
  constructor
  · rintro ⟨y,p,q⟩
    exact ⟨_,(outline_eq _ _ _).mp p,(stampShift _ _ _).mpr q⟩
  · rintro ⟨y,p,q⟩
    refine ⟨y-v.origin 160,(outline_eq _ _ _).mpr ?_,(stampShift _ _ (v.origin 160)).mp ?_⟩
    · simpa using p
    · simpa using q

theorem samplesShift (c : ℤ) (d : ℕ) :
    samples c d = (samples 0 d).map fun x => x + c := by
  simp only [samples,List.map_map,Function.comp_def]
  exact congrArg (fun f => (List.range (2*d)).map f) (funext fun i => by omega)

theorem squareShift (c : Pt) (d : ℕ) :
    square c d = (square 0 d).map fun x => x + c := by
  unfold square
  rw [samplesShift c.1,samplesShift c.2]
  simp only [List.flatMap_map,List.map_map,List.map_flatMap,Function.comp_def,
    Prod.fst_zero,Prod.snd_zero]
  rfl

def delta (v : Node) (x : Pt) := x - anchor (v.origin 160)

open scoped Classical

theorem cellsShift (L : ℕ) (v : Node) (d : ℕ) :
    (cells L designs v d).map (fun p => delta v p.val) =
      (square 0 d).filter (fun x => decide (x ∈ expand (outline (kind v) (window L v)))) := by
  unfold Trace.cells
  rw [squareShift]
  induction square 0 d with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,List.filterMap_cons,List.filter_cons]
    have e := (cellTest_iff L designs v (x+anchor (v.origin 160))).trans
      (carrierShift L v x).symm
    by_cases a : cellTest L designs v (x+anchor (v.origin 160)) = true
    · rw [dite_eq_left a,decide_eq_true (e.mp a)]
      simp only [List.map_cons,ih,ite_true]
      simp [delta]
    · rw [dite_eq_right a,decide_eq_false (mt e.mpr a)]
      exact ih

def relativeCode (x : Pt) := numberPair (x.1+18000).toNat (x.2+18000).toNat

def padCode {L : ℕ} {v : Node} (p : Pad L designs v) := relativeCode (delta v p.val)

theorem pad_inj {L : ℕ} {v : Node} : Function.Injective (padCode (L:=L) (v:=v)) := by
  intro a b h
  obtain ⟨e,f⟩ := numberPair_inj.mp h
  exact addr_inj (Prod.ext (Fin.ext e) (Fin.ext f))

theorem squareRows (d : ℕ) {v : A → Node} (p : Len w n) (q : Fast w (fun x => nodeWord (v x))) :
    Rows w (fun x => Trace.cells (n x) designs (v x) d) (fun _ => padCode) := by
  refine ((smallOutline p q).post fun S => encodeList (((square 0 d).filter
    (fun x => decide (x ∈ expand S))).map relativeCode)).change fun x => ?_
  dsimp only
  exact (congrArg (fun ys => encodeList (ys.map relativeCode)) (cellsShift (n x) (v x) d).symm).trans (by rw [List.map_map])

theorem squareList {v : A → Node} (p : Len w n) (q : Fast w (fun x => nodeWord (v x))) :
    Given w (fun x => squares (n x) (v x)) (fun _ => padCode) := by
  simp only [Given,squares]
  exact squareRows 18000 p q

end
end VertexMachine.Board
