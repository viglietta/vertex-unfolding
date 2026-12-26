import VertexMachine.PrintAngles
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR DiskSection
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false

open Board (sum prod Small)
open Param (constant)
namespace Print
variable {A B : Type} {w : A → Word} {u : B → Word}
  {D : A → Type} [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
  {d : ∀ x, D x → Word} {p : ∀ x, D x → Fin 3 → Alg.P} {m : A → ℚ}

theorem notLess {i j : A → ℚ} (a : Qval w i) (b : Qval w j) :
    Bit w (fun x => decide (i x ≤ j x)) := by
  refine (bneg (Param.less b a)).change fun x => ?_
  congr 1

theorem both {f g : A → Prop} [∀ x, Decidable (f x)] [∀ x, Decidable (g x)]
    [∀ x, Decidable (f x ∧ g x)]
    (a : Bit w fun x => decide (f x)) (b : Bit w fun x => decide (g x)) :
    Bit w fun x => decide (f x ∧ g x) := by
  refine (band a b).change fun _ => ?_
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp

theorem impl {f g : A → Prop} [∀ x, Decidable (f x)] [∀ x, Decidable (g x)]
    (a : Bit w fun x => decide (f x)) (b : Bit w fun x => decide (g x)) :
    Bit w fun x => decide (f x → g x) := by
  refine (bor (bneg a) b).change fun _ => ?_
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [imp_iff_not_or]

theorem finiteAll {n : ℕ} {p : A → Fin n → Prop} [∀ x, DecidablePred (p x)]
    (s : ∀ i, Bit w fun x => decide (p x i)) : Bit w fun x => decide (∀ i, p x i) := by
  refine (allSmall (List.finRange n) (p:=fun x i => decide (p x i)) s).change fun x => ?_
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp

namespace Angles
variable {k : A → ℚ} {i j : ∀ x, D x}

theorem score (h : Angles w d p m) (b : Qval w k) (s : Fast w (fun x => d x (i x))) :
    Qval w (fun x => Angle.score (p x) (k x) (i x)) := by
  apply addQ _ (constant 1)
  apply Param.castQ
  apply Family.card _ h.inj
  apply h.family.filter
  intro B u j l g q
  exact Param.less (atAngle (h.point j l g q 0) (constant 0) (b.via j g))
    (atAngle (h.point j (fun y => i (j y)) g (s.via j g) 0) (constant 0) (b.via j g))

theorem unique (h : Angles w d p m) (b : Qval w k) (s : Fast w (fun x => d x (i x)))
    (t : Fast w (fun x => d x (j x))) :
    Bit w (fun x => decide (i x ≠ j x →
      Angle.score (p x) (k x) (i x)+1 ≤ Angle.score (p x) (k x) (j x) ∨
      Angle.score (p x) (k x) (j x)+1 ≤ Angle.score (p x) (k x) (i x))) := by
  have a := h.score b s
  have c := h.score b t
  have y := bor (notLess (addQ a (constant 1)) c) (notLess (addQ c (constant 1)) a)
  apply impl
  · exact (bneg (s.eq t)).change fun x => by simp [(h.inj _).eq_iff]
  · exact y.change fun _ => by simp

theorem compare (h : Angles w d p m) (b : Qval w k) (s : Fast w (fun x => d x (i x)))
    (t : Fast w (fun x => d x (j x))) :
    Bit w (fun x => decide (Angle.score (p x) (k x) (i x)+1 ≤ Angle.score (p x) (k x) (j x) →
      ∀ a c, Angle.atAngle (p x (i x) a)
        (Angle.split (Angle.count (D x)) (Angle.score (p x) (k x) (i x))) (k x) <
        Angle.atAngle (p x (j x) c)
        (Angle.split (Angle.count (D x)) (Angle.score (p x) (k x) (i x))) (k x))) := by
  have a := h.score b s
  have c := h.score b t
  have cut := splitAngle h.count a
  apply impl (notLess (addQ a (constant 1)) c)
  apply finiteAll
  intro l
  apply finiteAll
  intro r
  exact Param.less (atAngle (h.point id i (Fast.self _) s l) cut b)
    (atAngle (h.point id j (Fast.self _) t r) cut b)

theorem test (h : Angles w d p m) (b : Qval w k) :
    Bit w (fun x => decide (Angle.test (m x) (p x) (k x))) := by
  have a : Qval w (fun x => |k x|) :=
    (Param.maxQ b (Param.negQ b)).change fun _ => by simp only [abs_eq_max_neg]
  have t := notLess (mulQ (mulQ (mulQ (constant 120) h.scale) h.count) a) (constant 1)
  unfold Angle.test
  apply both t
  apply both
  · apply h.family.every
    intro B u j i g s
    apply (h.via j g).family.every
    intro C v r l y z
    exact ((h.via j g).via r y).unique ((b.via j g).via r y) (s.via r y) z
  · apply h.family.every
    intro B u j i g s
    apply (h.via j g).family.every
    intro C v r l y z
    exact ((h.via j g).via r y).compare ((b.via j g).via r y) (s.via r y) z

theorem selected (h : Angles w d p m) : Qval w fun x => Angle.selected (m x) (p x) := by
  apply Family.minimum (v:=fun _ => 0) _ (constant 0)
  apply h.events.samples.filter
  exact fun j _ g s => (h.via j g).test s

theorem assign (h : Angles w d p m) (s : Fast w (fun x => d x (i x))) :
    Qval w (fun x => Angle.assign (m x) (p x) (i x)) := h.score h.selected s

end Angles
end Print

end
end VertexMachine
