import VertexDecision.UniversalShearTime

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.Shear
open Cap Cap.Pins Tilt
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
  {M C : ∀ i, R i → Tilt.P2}


section
variable {U K R : Type} {A : Pins U K R}
    [Fintype K] [DecidableEq U] [DecidableEq R]

def parentPin (A : Pins U K R) (k : K ≃ Fin (Fintype.card K)) (u : U) (x : R) : Bool :=
  decide (u ≠ A.owner A.root ∧ x = (pathInfo A A.root (order k) u).2.2.1)

theorem parentPin_iff [Fintype U] (k : K ≃ Fin (Fintype.card K))
    {P : A.Ancestry} (root : P.root = A.owner A.root) (u : U) (x : R) :
    parentPin A k u x = true ↔ u ≠ P.root ∧ x = P.entry u := by
  obtain ⟨Q,eq,r⟩ := rooted A A.root (order k) (order_all k)
  rw [parentPin,decide_eq_true_eq,← root,← r]
  exact and_congr_right fun h => by rw [(same_entry (root.trans eq.symm) u h).1]
end

theorem parentPinT (s : PinsTime w pU pK e a r k)
    {j : ∀ i, U i} {x : ∀ i, R i} (v : Fast w fun i => pU i (j i)) (y : Fast w fun i => e i (x i)) :
    Bit w fun i => parentPin (a i) (k i) (j i) (x i) := by
  have u := sameT s.panels v (s.own.get s.root)
  have p := sameT s.flags.inj y (s.entryT.get v)
  exact (band (bneg u) p).change fun _ => by simp [parentPin]

theorem parentT (s : PinsTime w pU pK e a r k)
    {P : ∀ i, (a i).Ancestry} (root : ∀ i, (P i).root = (a i).owner (a i).root)
    {j : ∀ i, U i} {x : ∀ i, R i} (v : Fast w fun i => pU i (j i)) (y : Fast w fun i => e i (x i)) :
    Bit w fun i => decide (j i ≠ (P i).root ∧ x i = (P i).entry (j i)) := by
  refine (parentPinT s v y).change fun i => ?_
  congr 1
  exact Bool.eq_iff_iff.mpr ((parentPin_iff _ (root i) _ _).trans decide_eq_true_iff.symm)

end VertexDecision.Universal.Shear
