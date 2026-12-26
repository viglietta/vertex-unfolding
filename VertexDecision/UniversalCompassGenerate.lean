import VertexDecision.UniversalCompassTime
import VertexDecision.UniversalWideTimeBridge

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.Compass
open Cap Cap.Pins Tilt VertexDecision.Dyadic
open scoped Classical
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


theorem generate (s : PinsTime w pU pK e a r k) (c : Maps w e (fun _ => xy) C)
    {task : A → Prop}
    (first : ∀ i, ∃ P : (a i).Ancestry, P.root = (a i).owner (a i).root ∧
      ∃ V z, Prototype P V z ∧ (a i).Same (C i) V)
    (valid : ∀ i, (a i).ConvexRows (real2 ∘ C i))
    (matches_iff : ∀ i, (a i).Paper (real2 ∘ C i) ↔ task i)
    (plates : ∀ x u, Flags.mass ((a x).plates.uses u) ≤ 12)
    (privateStart : ∀ x i, (a x).pin i ≠ (a x).plates.start)
    (yes : ∀ x, task x → ∃ y t,
      (a x).Clean (real2 ∘ C x) y ∧ StripCore.South (a x) y t) :
    ∃ out : A → Word, Fast w out ∧ ∀ x, WideTime.Tested (out x) 12 (task x) := by
  choose P root z using first
  obtain ⟨M,Z,b,d,t,p,ax,m,q,wc⟩ := timed s c (P:=P) root valid z
  obtain ⟨n,F,h,f,data⟩ := Shear.assembleT s c d (P:=P) root p ax m
    (fun i u => (plates i u).trans (by decide)) t wc matches_iff
  exact WideTime.bridge s h c d f (task:=task) (z:=Z) data
    (fun x => down (q x)) plates privateStart yes

end VertexDecision.Universal.Compass
