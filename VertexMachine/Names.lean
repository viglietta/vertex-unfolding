import VertexMachine.Rays
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

namespace Param
variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ} {p q : A → ℚ}
open Dyadic

open Scan

variable {X : A → Type} [∀ x, Fintype (X x)]
  {c : ∀ x, X x → Word}
  {d : ∀ x, X x ≃ Fin (Fintype.card (X x))}

structure Names (w : A → Word) {X : A → Type} [∀ x, Fintype (X x)]
    (c : ∀ x, X x → Word) (d : ∀ x, X x ≃ Fin (Fintype.card (X x))) : Prop where
  inj : ∀ x, Function.Injective (c x)
  rows : Rows w (fun x => order (d x)) c

theorem ordered {T : Type} [Fintype T] [DecidableEq T] (l : Listing T) :
    order l.names = l.unique := by
  apply List.ext_getElem
  · exact (order_size _).trans l.length.symm
  intro i a b
  simp only [order,List.getElem_map,List.getElem_finRange,Listing.names,Equiv.coe_fn_symm_mk]
  rfl

theorem named [∀ i, DecidableEq (X i)] {l : ∀ x, Listing (X x)}
    (h : Board.Given w l c) (j : ∀ x, Function.Injective (c x)) :
    Names w c (fun x => (l x).names) :=
  ⟨j,(Rows.dedup h j).change fun x => by simp only [ordered,Listing.unique]⟩

theorem Names.via (h : Names w c d) (j : B → A) (s : Fast u fun i => w (j i)) :
    Names u (fun i => c (j i)) (fun i => d (j i)) :=
  ⟨fun i => h.inj (j i),Rows.via h.rows j s⟩

theorem Names.count (h : Names w c d) : Len w fun x => Fintype.card (X x) :=
  changeNat (Rows.size h.rows) (fun _ => order_size _)

theorem Names.backward (h : Names w c d) {i : ∀ x, Fin (Fintype.card (X x))} (v : Ix w i) :
    Fast w fun x => c x ((d x).symm (i x)) := by
  refine (Rows.pick h.rows (fun x => Fin.cast (order_size _).symm (i x)) v).change fun x => ?_
  simp [order]
  rfl

theorem Names.forward (h : Names w c d) {i : ∀ x, X x} (v : Fast w fun x => c x (i x)) :
    Ix w fun x => d x (i x) := by
  classical
  refine changeNat (Source.index h.rows h.inj _ v) fun x => ?_
  have nodup : (order (d x)).Nodup := (List.nodup_finRange _).map (d x).symm.injective
  have t := List.Nodup.idxOf_getElem nodup (i := (d x (i x)).val)
    (by rw [order_size]; exact Fin.isLt _)
  simpa [order] using t

theorem sumNames (h : Names w c d) {f : ∀ x, X x → ℚ}
    (s : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → X (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => c (j x) (i x)) →
      Qval v (fun x => f (j x) (i x))) : Qval w fun x => ∑ i, f x i := by
  have t := Rows.transform h.rows (d:=fun x i => ratWord (f x i)) s
  refine (sumQ (f:=f) t).change fun x => congrArg ratWord ?_
  dsimp only
  rw [order,List.map_map,← List.ofFn_eq_map, List.sum_ofFn]
  exact Equiv.sum_comp (d x).symm (f x)

theorem radiusT (h : Names w c d) {g : ∀ x, X x → Tilt.P2} (r : Len w n)
    (s : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → X (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => c (j x) (i x)) →
      XY v (fun x => g (j x) (i x))) : Qval w fun x => radius (n x) (g x) := by
  unfold radius
  apply addQ (constant 1)
  apply mulQ (castQ r)
  apply addQ (constant 1)
  apply sumNames h
  intro B v j i a b
  have t := s j i a b
  apply sumNames (h.via j a)
  intro C u k l m e
  have y := s (fun z => j (k z)) l (a.via k m) e
  have x1 := subQ (t.x.via k m) y.x
  have x2 := subQ (t.y.via k m) y.y
  exact addQ (mulQ x1 x1) (mulQ x2 x2)

end Param
end
end VertexMachine
