import VertexDecision.UniversalCompassSelectTime
import VertexDecision.UniversalShear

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


variable {P : ∀ i, (a i).Ancestry}

theorem allowanceT (h : Len w n) : Len w fun i => allowance (n i) :=
  ((Len.const 5).mul ((Len.const 32).mul (h.add (Len.const 1)))).add (Len.const 5)

theorem timed (s : PinsTime w pU pK e a r k) (c : Maps w e (fun _ => xy) C)
    (root : ∀ i, (P i).root = (a i).owner (a i).root)
    (valid : ∀ i, (a i).ConvexRows (real2 ∘ C i))
    (exists_proto : ∀ i, ∃ V z, Prototype (P i) V z ∧ (a i).Same (C i) V) :
    ∃ M : ∀ i, R i → P2, ∃ z : ∀ i, U i → ℝ, ∃ b,
      Maps w e (fun _ => xy) M ∧ Len w b ∧
      (∀ i, Prototype (P i) (M i) (z i)) ∧
      (∀ i, (a i).DistinctX (real2 ∘ M i)) ∧
      (∀ i, (a i).Same (C i) (M i)) ∧ (∀ i, (a i).Descends (M i)) ∧
      ∀ i u, SmallRat (b i) (z i u) := by
  obtain ⟨n,t,size⟩ := Shear.priceT s.everyFlag c
  let Y := fun i => result (order (r i)) (n i) (P i) (C i)
  have d : Maps w e (fun _ => xy) Y := resultT s c t root
  obtain ⟨m,g,q⟩ := Shear.priceT s.everyFlag d
  have met (i) : (a i).Same (C i) (Y i) := kept _ _ _ _
  have local_ok (i) : ∀ u, Local (P i) (C i) u (real2 ∘ Y i) := by
    obtain ⟨V,z,proto,measure⟩ := exists_proto i
    exact selected (order_all _) (size i) (valid i) (root i) proto measure
  let b := fun i => n i + m i
  have correct (i) := assemble (n:=b i) (M:=Y i) (C:=C i) (P i)
    (fun x => (size _ x).mono (Nat.le_add_right _ _))
    (fun x => (q _ x).mono (Nat.le_add_left _ _)) (local_ok i) (valid i) (turned (valid i) _ _ _)
    (met i)
  choose z proto cost using fun i => (correct i).2.2
  exact ⟨Y,z,_,d,allowanceT (t.add g),proto,fun i => (correct i).2.1,met,
    fun i => (correct i).1,cost⟩

end VertexDecision.Universal.Compass
