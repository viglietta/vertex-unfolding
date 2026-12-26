import VertexMachine.Bands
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

open Tilt Scan
set_option linter.unusedSectionVars false

theorem familySubset {D : Type} [DecidableEq D] {c : D → Word}
    {s t : A → Finset D} (inj : Function.Injective c)
    (a : Print.Family w s (fun _ => c)) (b : Print.Family w t (fun _ => c)) :
    Bit w fun i => decide (s i ⊆ t i) := by
  obtain ⟨l,x,e⟩ := a
  obtain ⟨r,y,g⟩ := b
  have z := Rows.any x (d:=fun i v => !decide (v ∈ r i))
    (fun j i h u => bneg (Rows.member (Rows.via y j h) (fun _ => inj) i u))
  refine (bneg z).change fun i => ?_
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [e,g,Finset.subset_iff]

theorem xyInj : Function.Injective xy :=
  Source.prod_inj Print.ratInj Print.ratInj

theorem polarity {s : A → Finset P2} {x : A → P2}
    (a : Print.Family w s (fun _ => xy)) (v : XY w x) (sig : Signs) :
    Bit w fun i => decide ((x i,s i) ∈ sig) := by
  induction sig using Finset.induction_on with
  | empty => exact (Fast.const [false]).change fun _ => by simp
  | @insert p l _ ih =>
    have b : Print.Family w (fun _ => p.2) (fun _ => xy) :=
      ⟨fun _ => p.2.toList,Fast.const _,fun _ _ => by simp⟩
    have y := band (familySubset xyInj a b) (familySubset xyInj b a)
    have u := sameT (e:=fun _ => xy) (y:=fun _ => p.1) (fun _ => xyInj) v.code (Fast.const _)
    refine (bor (band u y) ih).change fun i => ?_
    congr 1
    apply Bool.eq_iff_iff.mpr
    have eq (x y : Finset P2) : x ⊆ y ∧ y ⊆ x ↔ x = y :=
      ⟨fun z => Finset.Subset.antisymm z.1 z.2,by rintro rfl; exact ⟨fun _ a => a,fun _ a => a⟩⟩
    simp [Prod.ext_iff,eq]

open Scan Cap
set_option synthInstance.maxSize 16384
variable {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
    {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
    {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
    {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}


namespace PinsTime
variable (s : PinsTime w pU pK e a r k)
include s

theorem everyFlag : Print.All w e :=
  ⟨_,s.flags.rows,fun i _ => iff_of_true (order_all _ _) (Finset.mem_univ _)⟩

variable {M : ∀ i, R i → Tilt.P2} (c : Maps w e (fun _ => xy) M)
include c

theorem signedT (sig : Signs) (b : ℚ) {x : ∀ i, R i} (v : Fast w fun i => e i (x i)) :
    Qval w fun i => signed (a i).owner (M i) sig b (x i) := by
  have p := xyT (c.get v)
  have z := s.everyFlag.filter (p:=fun i y => (M i (x i)).1 < (M i y).1)
    (fun j y h g => less (p.x.via j h) (xyT (c.call j y h g)).x)
  have t := addQ (constant (b+4)) (mulQ (constant 4) (castQ (z.card s.flags.inj)))
  have y : Print.Family w (fun i => sides (a i).owner (M i) (x i)) (fun _ => xy) := by
    unfold sides
    apply Print.Family.image _ c.call
    apply Print.Family.filter s.everyFlag
    intro B u j i h f
    have h1 := sameT (fun z => s.panels (j z)) (s.own.call j i h f) ((s.own.get v).via j h)
    have h2 := sameT (fun z => s.flags.inj (j z)) f (v.via j h)
    exact (band h1 (bneg h2)).change fun _ => by simp
  refine ((polarity y p sig).branch t (negQ t)).change fun i => ?_
  simp only [signed,decide_eq_true_eq]
  split <;> rfl

end PinsTime

end Param
end
end VertexMachine
