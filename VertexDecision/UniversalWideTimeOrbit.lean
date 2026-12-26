import VertexDecision.UniversalWideTimeSeek

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.WideTime
open Cap Cap.Plates
open VertexMachine.Param.PinsTime (side tok)
open VertexMachine.Board (prod)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ}
  {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
  {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
  {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
  {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}

theorem size_limit {Z F V W : Type} [Fintype Z] {D : Blocks Z F V W} (C : D.Cycles)
    (f : F) : C.size f ≤ Fintype.card Z := by
  let j := fun i : Fin (C.size f) => D.atRank f i.val
  have eq (i : Fin (C.size f)) : C.rank (j i) = i.val := C.index i.isLt
  have q : Function.Injective j := fun i k h =>
    Fin.ext ((eq i).symm.trans ((congrArg C.rank h).trans (eq k)))
  simpa using Fintype.card_le_of_injective _ q

section
variable (s : PinsTime w pU pK e a r k)
include s

theorem atRankT {z : ∀ x, Token (R x)} (v : Fast w (fun x => tok (e x) (z x)))
    (l : Len w n) : Fast w fun x => tok (e x) (((a x).plates.subdivision (a x).visible).atRank (((a x).plates.subdivision (a x).visible).block (z x)) (n x)) := by
  let y (x) := ((a x).plates.subdivision (a x).visible).atRank (((a x).plates.subdivision (a x).visible).block (z x))
  have all : Rows w (fun x => pairs (r x) 6) (fun x => tok (e x)) := pairRows s.flags
  refine iterateBounded (value:=fun x i => tok (e x) (y x i)) l all ?_ ?_ ?_
  · refine (s.hubT v).change fun x => ?_
    rw [hub_eq (a x) _ (order_all (k x))]
    rfl
  · exact fun x i => memberBound _ _ (pairs_all (r x) (y x (i+1)))
  intro B u j i g h
  refine ((s.via j g).forwardT (z:=fun x => y (j x) (i x)) h).change fun x => ?_
  rw [forward_eq (a (j x)) _ (order_all (k (j x)))]
  unfold y
  rw [Blocks.atRank_succ]
  rfl

theorem rankT {z : ∀ x, Token (R x)} (v : Fast w (fun x => tok (e x) (z x))) :
    Len w fun x => ((a x).plates.blocksCyclic (a x).visible).rank (z x) := by
  apply firstMatch (p:=fun x i => decide (((a x).plates.subdivision (a x).visible).atRank (((a x).plates.subdivision (a x).visible).block (z x)) i = z x))
    ((Len.const 6).mul s.flags.count)
  · intro B u j i g h
    have t := s.via j g
    have b := v.via j g
    exact sameT t.tokenInj (atRankT t (z:=fun x => z (j x)) b h) b
  · intro x
    apply (((a x).plates.blocksCyclic (a x).visible).before _).trans_le
    have q := size_limit ((a x).plates.blocksCyclic (a x).visible) (((a x).plates.subdivision (a x).visible).block (z x))
    simpa [Token,Fintype.card_prod,Nat.mul_comm] using q
  · exact fun x => decide_eq_true (((a x).plates.blocksCyclic (a x).visible).arrive _)
  exact fun x i h => ((a x).plates.blocksCyclic (a x).visible).minimal (of_decide_eq_true h)

theorem sizeT {z : ∀ x, Token (R x)} (v : Fast w (fun x => tok (e x) (z x))) :
    Len w fun x => ((a x).plates.blocksCyclic (a x).visible).size (((a x).plates.subdivision (a x).visible).block (z x)) := by
  let b (x) := ((a x).plates.subdivision (a x).visible).next.symm (((a x).plates.subdivision (a x).visible).hub (z x))
  have t : Fast w (fun x => tok (e x) (b x)) := by
    refine (s.backwardT (z:=fun x => Scan.hub (a x) (order (k x)) (z x)) (s.hubT v)).change
      fun x => ?_
    rw [backward_eq (a x) _ (order_all (k x)),hub_eq (a x) _ (order_all (k x))]
    rfl
  exact (rankT s (z:=b) t).add (Len.const 1)

theorem stripPointT {i : ∀ x, Side (a x).Tile}
    (v : Fast w (fun x => side (a x) (e x) (i x))) :
    Fast w fun x => tok (e x) (((a x).plates.blocksCyclic (a x).visible).vertex (i x)) := by
  unfold side prod at v
  have h : Fast w fun x => tok (e x) (i x).2.val := right v
  exact atRankT s h (cornerLen (sizeT s h)
    (VertexMachine.Source.len_sub (rankT s h) (Len.const 1)) (i:=fun x => (i x).1) (left v))

end

end VertexDecision.Universal.WideTime
