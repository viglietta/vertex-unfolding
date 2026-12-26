import VertexDecision.UniversalWideTimeOrbit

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



omit [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem cornerTurnT {i : ∀ x, Side (a x).Tile}
    (v : Fast w (fun x => side (a x) (e x) (i x))) :
    Fast w (fun x => side (a x) (e x) (turn (i x))) := by
  unfold side prod at v
  exact ((VertexMachine.Board.byPairs (left v)).post
    (fun l : Fin 3 => VertexMachine.key (l+1))).pair (right v)

omit [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem seamT {z : ∀ x, Token (R x)} (v : Fast w (fun x => tok (e x) (z x))) :
    Fast w (fun x => tok (e x) (Plates.seam (z x))) := by
  unfold tok prod at v
  apply VertexMachine.Board.byPairs (right v)
    (fun l x => tok (e x) (Plates.seam ((z x).1,l)))
  intro l
  fin_cases l <;> exact (left v).pair (Fast.const _)

section
variable (s : PinsTime w pU pK e a r k)
include s

theorem readPair {i : ∀ x, Side (a x).Tile}
    (p : Fast w fun x => tok (e x) (((a x).plates.blocksCyclic (a x).visible).vertex (i x)))
    (q : Fast w fun x => tok (e x) (((a x).plates.blocksCyclic (a x).visible).vertex (turn (i x)))) :
    Fast w (fun x => side (a x) (e x) (i x)) := by
  let us := fun x => tiles (a x) (order (k x)) (order_all (k x)) (r x)
  let f (x : A) (y : Side (a x).Tile) :=
    decide (((a x).plates.blocksCyclic (a x).visible).vertex y = ((a x).plates.blocksCyclic (a x).visible).vertex (i x)) &&
      decide (((a x).plates.blocksCyclic (a x).visible).vertex (turn y) = ((a x).plates.blocksCyclic (a x).visible).vertex (turn (i x)))
  have rows : Rows w us (fun x => Print.tile (a x) (e x)) := s.tileRows
  apply singleMatch (VertexMachine.Source.crossed (VertexMachine.enum (Len.const 3)) rows) (p:=f)
  · intro B v j y g h
    have d := s.via j g
    have t : Fast v fun x => side (a (j x)) (e (j x)) (y x) := h
    exact VertexMachine.band (sameT d.tokenInj (stripPointT d t) (p.via j g))
      (sameT d.tokenInj (stripPointT d (cornerTurnT t)) (q.via j g))
  · intro x
    simp [Restrict.cross,us,tiles_all]
    exact ⟨(i x).1,(i x).2.val.1,(i x).2.val.2,(i x).2.property,rfl⟩
  intro x y
  simp only [f,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => ((a x).plates.blocksCyclic (a x).visible).edge_inj h.1 h.2,by rintro rfl;exact ⟨rfl,rfl⟩⟩

theorem stepT {z : ∀ x, Token (R x)} (v : Fast w (fun x => tok (e x) (z x))) :
    Fast w fun x => tok (e x) ((a x).plates.proceed (z x)) := by
  refine (s.forwardT v).change fun x => ?_
  rw [forward_eq (a x) _ (order_all (k x))]
  rfl

theorem borderT {z : ∀ x, Token (R x)} (v : Fast w (fun x => tok (e x) (z x))) :
    Fast w fun x => side (a x) (e x) (((a x).plates.blocksCyclic (a x).visible).border (z x)) := by
  apply readPair s
  · exact v.change fun x => congrArg _ (((a x).plates.blocksCyclic (a x).visible).border_vertex _).symm
  exact (stepT s v).change fun x => congrArg _ (((a x).plates.blocksCyclic (a x).visible).border_turn _).symm

theorem partnerT {i : ∀ x, Side (a x).Tile} (t : Fast w fun x => side (a x) (e x) (i x)) :
    Fast w fun x => side (a x) (e x) (((a x).plates.blocksCyclic (a x).visible).partner (i x)) := by
  have p := stripPointT s t
  have q := stripPointT s (cornerTurnT t)
  have l := sameT s.tokenInj q (stepT s p)
  have u := seamT p
  have v := stepT s u
  apply readPair s
  · refine (l.branch u q).change fun x => ?_
    simp only [decide_eq_true_eq]
    split
    next h =>
      rw [((a x).plates.blocksCyclic (a x).visible).outer_partner h,
        ((a x).plates.blocksCyclic (a x).visible).border_vertex]
      rfl
    next h => rw [(((a x).plates.blocksCyclic (a x).visible).inner_partner h).1]
  refine (l.branch v p).change fun x => ?_
  simp only [decide_eq_true_eq]
  split
  next h =>
    rw [((a x).plates.blocksCyclic (a x).visible).outer_partner h,
      ((a x).plates.blocksCyclic (a x).visible).border_turn]
    rfl
  next h => rw [(((a x).plates.blocksCyclic (a x).visible).inner_partner h).2.1]

end

end VertexDecision.Universal.WideTime
