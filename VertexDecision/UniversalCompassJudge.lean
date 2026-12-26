import VertexDecision.UniversalCompassJudgeRoom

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

theorem separateT (s : PinsTime w pU pK e a r k)
    (m : Maps w e (fun _ => xy) M) (t : Fast w fun i => pU i (u i)) :
    Test w fun i => ∀ x y, (a i).owner x = u i → (a i).owner y = u i → x ≠ y →
      (real2 (M i x)).1 ≠ (real2 (M i y)).1 := by
  apply everyPairT s.flags
  intro B b j x y h l p
  have f := s.via j h
  have z := t.via j h
  refine (equalT f.panels (f.own.get l) z).imp ((equalT f.panels (f.own.get p) z).imp
    ((equalT f.flags.inj l p).neg.imp ?_))
  exact (of_iffT ((xyT (m.call j x h l)).x.eq (xyT (m.call j y h p)).x)
    (φ:=fun i => (real2 (M (j i) (x i))).1 = (real2 (M (j i) (y i))).1)
    (fun _ => by simp [Print.ratInj.eq_iff,real2])).neg

theorem descT (s : PinsTime w pU pK e a r k)
    (m : Maps w e (fun _ => xy) M) (t : Fast w fun i => pU i (u i)) :
    Test w fun i => (a i).owner (a i).root = u i →
      (real2 (M i (a i).root)).2 < (real2 (M i (a i).plates.start)).2 := by
  refine (equalT s.panels (s.own.get s.root) t).imp ?_
  exact of_iffT (less (xyT (m.get s.root)).y (xyT (m.get (s.back.get s.root))).y)
    fun _ => by simp [real2]; rfl

end

theorem firstT (s : PinsTime w pU pK e a r k)
    (root : ∀ i, (P i).root = (a i).owner (a i).root)
    (m : Maps w e (fun _ => xy) M) (t : Fast w fun i => pU i (u i)) :
    Test w fun i => ∀ x y, (a i).owner x = u i → (a i).owner y = u i → x ≠ y →
      (u i ≠ (P i).root ∧ x = (P i).entry (u i)) → (real2 (M i x)).1 < (real2 (M i y)).1 := by
  apply everyPairT s.flags
  intro B b j x y h l p
  have f := s.via j h
  have z := t.via j h
  have entry := Shear.parentT f (P:=fun i => P (j i)) (fun i => root (j i)) z l
  refine (equalT f.panels (f.own.get l) z).imp ((equalT f.panels (f.own.get p) z).imp
    ((equalT f.flags.inj l p).neg.imp ?_))
  refine Test.imp (φ:=fun i => u (j i) ≠ (P (j i)).root ∧ x i = (P (j i)).entry (u (j i)))
    (of_iffT entry fun _ => decide_eq_true_iff) ?_
  exact of_iffT (less (xyT (m.call j x h l)).x (xyT (m.call j y h p)).x)
    fun _ => by simp [real2]

theorem localT (s : PinsTime w pU pK e a r k)
    (root : ∀ i, (P i).root = (a i).owner (a i).root)
    (c : Maps w e (fun _ => xy) C) (m : Maps w e (fun _ => xy) M)
    (t : Fast w fun i => pU i (u i)) :
    Bit w fun i => decide (Local (P i) (C i) (u i) (real2 ∘ M i)) := by
  have all := (separateT s m t).conj ((firstT s root m t).conj
    ((descT s m t).conj (clearanceT s c m t)))
  refine all.rewrite (ψ:=fun i => Local (P i) (C i) (u i) (real2 ∘ M i)) ?_
  intro i
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.separate,h.first,h.desc,h.room⟩⟩

end VertexDecision.Universal.Compass
