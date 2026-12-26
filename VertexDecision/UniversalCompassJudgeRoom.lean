import VertexDecision.UniversalCompassJudgePair

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.Compass
open Cap Cap.Pins Tilt
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word} {n m : A → ℕ}
  {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
  {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
  {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
  {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}
  {M C : ∀ i, R i → Tilt.P2} {u : ∀ i, U i} {x y z : ∀ i, R i}
  {P : ∀ i, (a i).Ancestry}


section
omit [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]

theorem roomT {q : A → ℚ} (s : PinsTime w pU pK e a r k)
    (c : Maps w e (fun _ => xy) C) (t : Fast w fun i => pU i (u i))
    (v : Qval w q) : Test w fun i => Room (a i) (C i) (u i) (q i) := by
  unfold Room
  apply everyPairT s.flags
  intro B b j x y h l m
  have f := s.via j h
  have z := t.via j h
  refine (equalT f.panels (f.own.get l) z).imp
    ((equalT f.panels (f.own.get m) z).imp ((equalT f.flags.inj l m).neg.imp ?_))
  apply somePairT f.flags
  intro D d g i o w p r
  have a := f.via g w
  have k := z.via g w
  refine (equalT a.panels (a.own.get p) k).conj ((equalT a.panels (a.own.get r) k).conj ?_)
  have bound := limitT ((c.via j h).via g w) (l.via g w) (m.via g w) p r
  exact of_iffT (less (powQ ((v.via j h).via g w) 2) bound) fun _ => by
    rw [decide_eq_true_iff]
    norm_cast

def extentQ {U K R : Type} (A : Pins U K R) (M : R → P2) (x : R) :=
  |(M x).1-(M (A.along x)).1|

theorem extent_eq {U K R : Type} (A : Pins U K R) (M : R → P2) (x : R) :
    (extentQ A M x:ℝ) = extent A (real2 ∘ M) x := by simp [extentQ,extent,real2]

theorem extentT (s : PinsTime w pU pK e a r k)
    (m : Maps w e (fun _ => xy) M) (l : Fast w fun i => e i (x i)) :
    Qval w fun i => extentQ (a i) (M i) (x i) :=
  absQ (subQ (xyT (m.get l)).x (xyT (m.get (s.along.get l))).x)

theorem clearanceT (s : PinsTime w pU pK e a r k)
    (c : Maps w e (fun _ => xy) C) (m : Maps w e (fun _ => xy) M)
    (t : Fast w fun i => pU i (u i)) :
    Test w fun i => ∀ x z, (a i).owner x = u i →
      ((a i).point z = (a i).point x ∨ (a i).point z = (a i).point ((a i).along x)) →
      Room (a i) (C i) ((a i).owner z) (extent (a i) (real2 ∘ M i) x) := by
  apply everyPairT s.flags
  intro B b j x z h l p
  have f := s.via j h
  have touching := (pointT f p l).disj (pointT f p (f.along.get l))
  have openRoom := roomT f (c.via j h) (f.own.get p) (extentT f (m.via j h) l)
  refine (equalT f.panels (f.own.get l) (t.via j h)).imp (touching.imp ?_)
  exact openRoom.rewrite fun _ => by rw [extent_eq]

end

end VertexDecision.Universal.Compass
