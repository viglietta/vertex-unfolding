import VertexMachine.Walk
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

open Scan Cap
set_option synthInstance.maxSize 16384
variable {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
    {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
    {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
    {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}

structure Maps (w : A → Word) {X Y : A → Type} (s : ∀ i, X i → Word) (t : ∀ i, Y i → Word)
    (f : ∀ i, X i → Y i) : Prop where
  call : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → X (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => s (j x) (i x)) →
      Fast v (fun x => t (j x) (f (j x) (i x)))

theorem Maps.get {X Y : A → Type} {s : ∀ i, X i → Word} {t : ∀ i, Y i → Word}
    {f : ∀ i, X i → Y i} (z : Maps w s t f) {x : ∀ i, X i} (v : Fast w fun i => s i (x i)) :
    Fast w fun i => t i (f i (x i)) := z.call id x (Fast.self _) v

theorem Maps.via {X Y : A → Type} {s : ∀ i, X i → Word} {t : ∀ i, Y i → Word}
    {f : ∀ i, X i → Y i} (z : Maps w s t f) (j : B → A) (v : Fast u fun i => w (j i)) :
    Maps u (fun i => s (j i)) (fun i => t (j i)) (fun i => f (j i)) :=
  ⟨fun l x h b => z.call (fun i => j (l i)) x (v.via l h) b⟩

structure PinsTime (w : A → Word) {U K R : A → Type}
    [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
    (pU : ∀ i, U i → Word) (pK : ∀ i, K i → Word) (e : ∀ i, R i → Word)
    (a : ∀ i, Pins (U i) (K i) (R i)) (r : ∀ i, R i ≃ Fin (Fintype.card (R i)))
    (k : ∀ i, K i ≃ Fin (Fintype.card (K i))) : Prop where
  flags : Names w e r
  arms : Names w pK k
  panels : ∀ i, Function.Injective (pU i)
  count : Len w fun i => Fintype.card (U i)
  root : Fast w fun i => e i (a i).root
  own : Maps w e pU (fun i => (a i).owner)
  along : Maps w e e (fun i => (a i).along)
  first : Maps w pK e (fun i y => (a i).pin (.inl y))
  last : Maps w pK e (fun i y => (a i).pin (.inr y))

namespace PinsTime
variable (s : PinsTime w pU pK e a r k)
include s

theorem via (j : B → A) (v : Fast u fun i => w (j i)) :
    PinsTime u (fun i => pU (j i)) (fun i => pK (j i)) (fun i => e (j i))
      (fun i => a (j i)) (fun i => r (j i)) (fun i => k (j i)) :=
  ⟨s.flags.via j v,s.arms.via j v,fun i => s.panels _,s.count.via j v,s.root.via j v,
    s.own.via j v,s.along.via j v,s.first.via j v,s.last.via j v⟩

theorem lhs : Maps w pK pU (fun i => (a i).graph.left) := by
  constructor
  intro B v j i h t
  exact ((s.own.via j h).get (s.first.call j i h t)).change fun i => by simp [Pins.first]

theorem rhs : Maps w pK pU (fun i => (a i).graph.right) := by
  constructor
  intro B v j i h t
  exact ((s.own.via j h).get (s.last.call j i h t)).change fun i => by simp [Pins.second]

theorem back : Maps w e e (fun i => (a i).along.symm) := by
  constructor
  intro B v j i h t
  have d := s.via j h
  let f b y := decide ((a (j b)).along y = i b)
  have z := Print.findCode d.flags.rows (p:=f) (out:=fun b p => e (j b) (p.getD (i b)))
    (fun l x y u => sameT (fun b => d.flags.inj (l b))
      (d.along.call l x y u) (t.via l y)) t (fun _ _ _ u => u)
  refine z.change fun b => ?_
  cases eq : (order (r (j b))).find? (f b) with
  | none =>
    have bad := List.find?_eq_none.mp eq _ (order_all (r (j b)) ((a (j b)).along.symm (i b)))
    simp [f] at bad
  | some y =>
    have hh := List.find?_some eq
    have val : (a (j b)).along y = i b := of_decide_eq_true hh
    rw [← (Equiv.eq_symm_apply _).mpr val]
    rfl

end PinsTime

end Param
end
end VertexMachine
