import VertexMachine.Pins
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


namespace PinsTime
variable (s : PinsTime w pU pK e a r k)
include s

theorem hopT : Maps w e e fun i => hop (a i) (order (k i)) := by
  constructor
  intro B v j i h t
  have d := s.via j h
  have z := d.along.get t
  let L x y := (a (j x)).pin (.inl y)
  let G x y := (a (j x)).pin (.inr y)
  let F x := (a (j x)).along (i x)
  let test x y := decide (L x y = F x ∨ G x y = F x)
  let result x (o : Option (K (j x))) := e (j x) (match o with
    | none => F x
    | some t => if L x t = F x then G x t else L x t)
  refine (Print.findCode d.arms.rows (p:=test) (out:=result) ?_ z ?_).change (fun b => ?_)
  · intro D u l f m b
    have q := z.via l m
    have p := sameT (fun x => d.flags.inj (l x)) (d.first.call l f m b) q
    have y := sameT (fun x => d.flags.inj (l x)) (d.last.call l f m b) q
    exact (bor p y).change fun x => by simp [test,L,G,F]
  · intro D u l f m b
    have p := d.first.call l f m b
    have y := d.last.call l f m b
    have q := sameT (fun x => d.flags.inj (l x)) p (z.via l m)
    refine (q.branch y p).change fun x => ?_
    simp only [result,L,G,F,decide_eq_true_eq]
    split <;> rfl
  · simp only [result,L,G,F,test,hop,swap]
    split <;> rename_i g <;> rw [g] <;> rfl

theorem pinEdges :
    Rows w (fun i => pins (a i).graph (a i).pin (order (k i)))
      fun i => edge (pU i) (Board.prod (e i) (e i)) := by
  unfold pins
  apply Source.bind s.arms.rows
  intro B v j i h t
  have b := s.first.call j i h t
  have c := s.last.call j i h t
  have d := s.lhs.call j i h t
  have f := s.rhs.call j i h t
  exact (d.pair (f.pair (c.pair b))).pair ((f.pair (d.pair (b.pair c))).pair (Fast.const []))

theorem pathT : Maps w pU (fun i => Board.prod (pU i) (Board.prod (e i) (e i)))
    fun i x => (pathInfo (a i) (a i).root (order (k i)) x).2 := by
  constructor
  intro B v j i h t
  have d := s.via j h
  have y := d.own.get d.root
  have z : Fast v fun x => Board.prod (e (j x)) (e (j x))
      ((a (j x)).root,(a (j x)).root) := d.root.pair d.root
  have m := recordT d.panels y z d.pinEdges ((Rows.size d.arms.rows).add (Len.const 1)) t
  refine ((sameT d.panels t y).branch (y.pair z) m).change fun x => ?_
  simp only [pathInfo,decide_eq_true_eq]
  split <;> rfl

theorem entryT : Maps w pU e fun i x => (pathInfo (a i) (a i).root (order (k i)) x).2.2.1 :=
  ⟨fun j i h t => left (right (s.pathT.call j i h t))⟩

theorem removed {z : ∀ i, K i} (b : Fast w fun i => pK i (z i)) :
    Rows w (fun i => without (a i).graph (order (k i)) (z i))
      fun i => edge (pU i) (pK i) := by
  unfold without
  apply Source.bind s.arms.rows
  intro B v j i h t
  have d := s.lhs.call j i h t
  have f := s.rhs.call j i h t
  have l := (d.pair (f.pair t)).pair ((f.pair (d.pair t)).pair (Fast.const []))
  have q := sameT (fun x => s.arms.inj (j x)) t (b.via j h)
  refine (q.branch (Fast.const []) l).change fun x => ?_
  simp only [decide_eq_true_eq]
  split <;> rfl

theorem sideT {z : ∀ i, K i} {x : ∀ i, U i} (b : Fast w fun i => pK i (z i))
    (t : Fast w fun i => pU i (x i)) :
    Bit w fun i => onLeft (a i).graph (order (k i)) (z i) (x i) :=
  visitedT s.panels (s.lhs.get b) (searchT s.panels (s.lhs.get b) (s.removed b)
    ((Rows.size s.arms.rows).add (Len.const 1))) t

end PinsTime

end Param
end
end VertexMachine
