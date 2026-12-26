import VertexDecision.UniversalCompassJudgeTest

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
variable {X : A → Type} [∀ i, Fintype (X i)] {l : ∀ i, X i ≃ Fin (Fintype.card (X i))}
    {E : ∀ i, X i → Word} {p : ∀ i, X i → X i → Prop}

theorem somePairT (s : Names w E l)
    (t : ∀ {B : Type} {b : B → Word} (j : B → A) (x y : ∀ i, X (j i)),
      Fast b (fun i => w (j i)) → Fast b (fun i => E (j i) (x i)) →
        Fast b (fun i => E (j i) (y i)) → Test b fun i => p (j i) (x i) (y i)) :
    Test w fun i => ∃ x y, p i x y := by
  apply someT s
  intro B b j x h z
  apply someT (s.via j h)
  intro D d m y a c
  exact t (fun i => j (m i)) (fun i => x (m i)) y (h.via m a) (z.via m a) c

theorem everyPairT (s : Names w E l)
    (t : ∀ {B : Type} {b : B → Word} (j : B → A) (x y : ∀ i, X (j i)),
      Fast b (fun i => w (j i)) → Fast b (fun i => E (j i) (x i)) →
        Fast b (fun i => E (j i) (y i)) → Test b fun i => p (j i) (x i) (y i)) :
    Test w fun i => ∀ x y, p i x y := by
  apply everyT s
  intro B b j x h z
  apply everyT (s.via j h)
  intro D d m y a c
  exact t (fun i => j (m i)) (fun i => x (m i)) y (h.via m a) (z.via m a) c
end

theorem point_eq {U K R : Type} (A : Pins U K R) (x y : R) :
    A.point x = A.point y ↔ x = y ∨ ∃ i,
      (x = A.pin (.inl i) ∧ y = A.pin (.inr i)) ∨
      (x = A.pin (.inr i) ∧ y = A.pin (.inl i)) := by
  constructor
  · intro h
    exact or_iff_not_imp_left.mpr (fun n => A.pair x y n h)
  rintro (rfl|⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩)
  · rfl
  · exact A.joint i
  exact (A.joint i).symm

omit [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] in
theorem pointT (s : PinsTime w pU pK e a r k)
    (l : Fast w fun i => e i (x i)) (m : Fast w fun i => e i (y i)) :
    Test w fun i => (a i).point (x i) = (a i).point (y i) := by
  simp only [point_eq]
  refine (equalT s.flags.inj l m).disj (someT s.arms ?_)
  intro B b j z h q
  have t := s.first.call j z h q
  have u := s.last.call j z h q
  have inj := (s.flags.via j h).inj
  exact ((equalT inj (l.via j h) t).conj (equalT inj (m.via j h) u)).disj
    ((equalT inj (l.via j h) u).conj (equalT inj (m.via j h) t))

theorem deltaT {a b : A → P2} (p : VertexMachine.Param.XY w a) (q : VertexMachine.Param.XY w b) :
    VertexMachine.Param.XY w fun i => a i - b i :=
  ⟨subQ p.x q.x,subQ p.y q.y⟩

theorem ratioT {a b : A → P2} (p : VertexMachine.Param.XY w a) (q : VertexMachine.Param.XY w b) :
    Qval w fun i => ratio (a i) (b i) :=
  divQ (powQ (subQ (mulQ p.x q.y) (mulQ p.y q.x)) 2)
    (addQ (mulQ p.x p.x) (mulQ p.y p.y))

theorem limitT {X : A → Type} {e : ∀ i, X i → Word} {C : ∀ i, X i → P2}
    {x y i j : ∀ u, X u}
    (c : Maps w e (fun _ => xy) C) (p : Fast w fun k => e k (x k))
    (q : Fast w fun k => e k (y k)) (b : Fast w fun k => e k (i k))
    (d : Fast w fun k => e k (j k)) : Qval w fun k => limit (C k) (x k) (y k) (i k) (j k) :=
  ratioT (deltaT (xyT (c.get p)) (xyT (c.get q))) (deltaT (xyT (c.get b)) (xyT (c.get d)))

end VertexDecision.Universal.Compass
