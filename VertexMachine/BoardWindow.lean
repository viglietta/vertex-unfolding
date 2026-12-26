import VertexMachine.BoardTaps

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

theorem Small.over {D E : Type} [Fintype D] [Nonempty E] {f : A → D → E}
    (h : ∀ i, Small w (fun x => f x i)) : Small w f := by
  classical
  let e : E := Classical.choice inferInstance
  suffices ∀ r : Finset D, Small w (fun x i => if i ∈ r then f x i else e) by
    simpa using this Finset.univ
  intro r
  induction r using Finset.induction_on with
  | empty => simpa using (Small.const (w:=w) (fun _ : D => e))
  | @insert a r _ ih =>
    apply ((h a).prod ih).map (fun q i => if i = a then q.1 else q.2 i) |>.change
    intro x
    funext i
    by_cases k : i = a <;> simp [k]

def nodeWord : Node → Word
  | .main i j => false :: numberPair i j
  | .aux i j => true :: numberPair i j

theorem nodeWord_inj : Function.Injective nodeWord := by
  intro x y h
  cases x <;> cases y <;> simp [nodeWord,numberPair_inj] at h ⊢ <;> exact h

theorem nodeRead {b : ∀ x, Spine.Body (n x)} (p : Fast w (fun x => branches (b x))) :
    Fast w (fun x => nodeWord (node (b x))) := p.change fun x => by cases b x <;> rfl

def endpoint (s : Slot) (l : Bool) := if l then s.left else s.right

private theorem pred {i : A → ℕ} (h : Len w i) : Len w (fun x => i x - 1) :=
  (h.drop (Len.const 1)).change fun x => by simp [rep,List.drop_replicate]

theorem endpointRead {i j : A → ℕ} {f : A → Fin 6} (p : Small w f) (a : Len w i) (b : Len w j)
    (l : Bool) : Fast w fun x => nodeWord (endpoint (slotAt (f x) (i x) (j x)) l) := by
  have P {k r : A → ℕ} (u : Bool) (hk : Len w k) (hr : Len w r) :
      Fast w (fun x => u :: numberPair (k x) (r x)) := (Fast.const [u]).cat (hk.pair hr)
  have a1 := a.add (Len.const 1)
  have a2 := a.add (Len.const 2)
  have b1 := b.add (Len.const 1)
  apply p (fun t x => nodeWord (endpoint (slotAt t (i x) (j x)) l))
  intro t
  cases l <;> fin_cases t
  · exact P false a1 b
  · refine ((eqNat a (Len.const 0)).branch (P false (Len.const 0) b1)
      (P true (pred a) b)).change fun x => ?_
    cases i x <;> rfl
  · exact P false a1 b1
  · exact P false a1 b1
  · exact P true a b
  · exact P false a2 b1
  · exact P false a b
  · exact P false a b
  · exact P true a b
  · exact P false a b
  · exact P false a b
  · exact P true a b

abbrev Tag := Fin 6 × Bool × Bool

def occurs (L : ℕ) (v : Node) (a : Tap.Address L) (t : Tag) : Bool :=
  decide (a.1 = t.1 ∧ decide (a.2.1.val = 0) = t.2.1 ∧
    (readPort a).slot.used L ∧ endpoint (readPort a).slot t.2.2 = v)

def window (L : ℕ) (v : Node) (t : Tag) :=
  (addresses L).data.any fun a => occurs L v a t

theorem windowRead {v : A → Node} (p : Len w n) (q : Fast w (fun x => nodeWord (v x))) :
    Small w (fun x => window (n x) (v x)) := by
  apply Small.over
  intro t
  apply Small.bit
  apply Rows.any (addressList p) (d:=fun x a => occurs (n x) (v x) a t)
  intro B u r a hw ha
  have hl : Len u (fun x => n (r x)) := p.via r hw
  have hf : Small u (fun x => (a x).1) := byPairs (left ha)
  have hi : Len u (fun x => (a x).2.1.val) := left (right ha)
  have hj : Len u (fun x => (a x).2.2.1.val) := left (right (right ha))
  have hz := Small.bit (eqNat hi (Len.const 0))
  have active := (hf.prod ((Small.bit (less hi hl)).prod ((Small.bit (less hj hl)).prod
    (Small.bit (less (hi.add (Len.const 1)) hl))))).map mask
  have eq := Small.bit ((endpointRead hf hi hj t.2.2).eq (q.via r hw))
  refine ((hf.prod (hz.prod (active.prod eq))).post fun z =>
    [decide (z.1=t.1 ∧ z.2.1=t.2.1 ∧ z.2.2.1=true ∧ z.2.2.2=true)]).change fun x => ?_
  simp [occurs,readPort,mask_ok,nodeWord_inj.eq_iff]

end
end VertexMachine.Board
