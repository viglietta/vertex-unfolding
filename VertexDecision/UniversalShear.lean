import VertexDecision.UniversalShearSource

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


open scoped Classical

theorem assemble (s : PinsTime w pU pK e a r k)
    (c : Maps w e (fun _ => xy) M) (t : Len w n)
    {P : ∀ i, (a i).Ancestry} {z : ∀ i, U i → ℝ} {task : A → Prop}
    (root : ∀ i, (P i).root = (a i).owner (a i).root)
    (proto : ∀ i, Prototype (P i) (M i) (z i))
    (axis : ∀ i, (a i).DistinctX (real2 ∘ M i))
    (metric : ∀ i x y, (a i).owner x = (a i).owner y →
      Flare.sq2 (real2 (M i x)-real2 (M i y)) = Flare.sq2 (real2 (C i x)-real2 (C i y)))
    (size : ∀ i u, Flags.mass ((a i).plates.uses u) ≤ 18)
    (orig : ∀ i x, SmallRat2 (n i) (real2 (C i x)))
    (rot : ∀ i x, SmallRat2 (n i) (real2 (M i x)))
    (width : ∀ i u, SmallRat (n i) (z i u))
    (matches_iff : ∀ i, (a i).Paper (real2 ∘ C i) ↔ task i) :
    Len w (fun i => bits (n i)) ∧
    Maps w pU (fun _ => xy) (fun i => output (a i) (k i) (M i) (n i)) ∧
    ∀ i, (a i).RawData (task i) (bits (n i)) (C i) (M i) (output (a i) (k i) (M i) (n i)) (z i) :=
  ⟨bitsT t,outputT s c t, fun i => raw _ (root i) (proto i) (axis i) (metric i)
    (size i) (orig i) (rot i) (width i) (matches_iff i)⟩

omit [∀ i, DecidableEq (U i)] in
theorem scalarPriceT {f : ∀ i, U i → ℚ}
    (names : Print.All w pU) (c : Maps w pU (fun _ => ratWord) f) :
    ∃ n, Len w n ∧ ∀ i x, SmallRat (n i) ((f i x):ℝ) := by
  obtain ⟨l,p,d⟩ := names
  have g := Rows.transform p (d:=fun i x => ratWord (f i x)) c.call
  refine ⟨_,(Rows.collect g).len,fun i x => (price _).mono ?_⟩
  exact dominates ((d i x).mpr (Finset.mem_univ x)) (fun y => ratWord (f i y))

theorem assembleT (s : PinsTime w pU pK e a r k)
    (c : Maps w e (fun _ => xy) C) (d : Maps w e (fun _ => xy) M)
    {P : ∀ i, (a i).Ancestry} {z : ∀ i, U i → ℝ} {task : A → Prop}
    (root : ∀ i, (P i).root = (a i).owner (a i).root)
    (proto : ∀ i, Prototype (P i) (M i) (z i))
    (axis : ∀ i, (a i).DistinctX (real2 ∘ M i))
    (metric : ∀ i x y, (a i).owner x = (a i).owner y →
      Flare.sq2 (real2 (M i x)-real2 (M i y)) = Flare.sq2 (real2 (C i x)-real2 (C i y)))
    (size : ∀ i u, Flags.mass ((a i).plates.uses u) ≤ 18)
    (t : Len w n) (width : ∀ i u, SmallRat (n i) (z i u))
    (matches_iff : ∀ i, (a i).Paper (real2 ∘ C i) ↔ task i) :
    ∃ n F, Len w n ∧ Maps w pU (fun _ => xy) F ∧
      ∀ i, (a i).RawData (task i) (n i) (C i) (M i) (F i) (z i) := by
  obtain ⟨p,h,e⟩ := priceT s.everyFlag c
  obtain ⟨q,g,r⟩ := priceT s.everyFlag d
  exact ⟨_,_,assemble s d ((h.add g).add t) root proto axis metric size
    (fun i x => (e i x).mono (by omega)) (fun i x => (r i x).mono (by omega))
    (fun i x => (width i x).mono (by omega)) matches_iff⟩

open Fabric
open WideTime (source label name uprightT)
attribute [local instance] Wide.closedInhab Wide.closedInhabPlates

theorem sourceData {M : ∀ i, (Wide.assembly i).Flag → P2}
    (d : Maps id (fun i => name (source true i)) (fun _ => xy) M)
    {P : ∀ i, (Wide.upright i).Ancestry} {z : ∀ i, Decor.Plates i → ℝ} {n : Word → ℕ}
    (root : ∀ i, (P i).root = (Wide.upright i).owner (Wide.upright i).root)
    (proto : ∀ i, Prototype (P i) (M i) (z i))
    (axis : ∀ i, (Wide.upright i).DistinctX (real2 ∘ M i))
    (metric : ∀ i x y, (Wide.upright i).owner x = (Wide.upright i).owner y →
      Flare.sq2 (real2 (M i x)-real2 (M i y)) =
        Flare.sq2 (real2 (marked i x)-real2 (marked i y)))
    (t : Len id n) (width : ∀ i u, SmallRat (n i) (z i u)) :
    ∃ n F, Len id n ∧ Maps id (fun i => label (source true i)) (fun _ => xy) F ∧
      ∀ i, (Wide.upright i).RawData (Wide.solved i) (n i) (marked i) (M i) (F i) (z i) :=
  assembleT uprightT markedT d root proto axis metric
    (fun i u => (Wide.sizes i u).trans (by decide)) t width marked_paper

end VertexDecision.Universal.Shear
