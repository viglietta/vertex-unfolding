import VertexMachine.PrintOrbit
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR DiskSection
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false

open Board (sum prod Small Given)
open Scan Cap Cap.Plates
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000

namespace Param
variable {A B : Type} {w : A → Word} {u : B → Word}
  {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
  {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
  {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
  {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}


namespace PinsTime

def tok {R : Type} (e : R → Word) : Token R → Word := prod e key
def side {U K R : Type} (a : Pins U K R) (e : R → Word) : Side a.Tile → Word :=
  prod key (Print.tile a e)

variable (s : PinsTime w pU pK e a r k)
include s

omit [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] in
theorem startT {z : ∀ x, Token (R x)} (v : Fast w (fun x => tok (e x) (z x))) :
    Fast w (fun x => Print.belt (e x) (Scan.start (a x) (z x))) := by
  unfold tok prod at v
  have p := left v
  have t := s.along.get p
  apply Board.byPairs (right v) (fun i x => Print.belt (e x) (Scan.start (a x) ((z x).1,i)))
  intro i
  fin_cases i <;> first | exact p.pair (Fast.const _) | exact t.pair (Fast.const _)

theorem baseT : Maps w (fun x => side (a x) (e x)) (fun x => Print.belt (e x))
    (fun x => Scan.base (a x) (order (k x))) := by
  constructor
  intro B v j i g t
  have d := s.via j g
  unfold side prod Print.tile at t
  have p : Fast v (fun x => tok (e (j x)) (i x).2.val) := right t
  apply Board.byPairs (left t) (fun l x => Print.belt (e (j x))
    (Scan.base (a (j x)) (order (k (j x))) (l,(i x).2)))
  intro l
  fin_cases l
  · exact d.startT p
  · exact d.startT (d.forwardT p)
  · exact d.startT (d.hubT p)

theorem rawT {i : ∀ x, Side (a x).Tile} (t : Fast w (fun x => side (a x) (e x) (i x))) :
    Fast w (fun x => tok (e x) (Scan.raw (a x) (order (k x)) (i x))) := by
  unfold side prod at t
  have p : Fast w (fun x => prod (e x) key (i x).2.val) := right t
  apply Board.byPairs (left t) (fun l x => tok (e x)
    (Scan.raw (a x) (order (k x)) (l,(i x).2)))
  intro l
  fin_cases l
  · exact p
  · exact s.forwardT p
  · exact s.backwardT p

omit [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] in
theorem tokenInj (x : A) : Function.Injective (tok (e x)) :=
  Source.prod_inj (s.flags.inj x) Source.key_inj

theorem liftT {z : ∀ x, Token (R x)} (v : Fast w (fun x => tok (e x) (z x))) :
    Fast w (fun x => prod key (tok (e x)) (Scan.lift (a x) (order (k x)) (z x))) := by
  have b := s.hubT v
  have m := s.forwardT v
  have p := sameT s.tokenInj v b
  have q := sameT s.tokenInj m b
  have i := (Fast.const (key (2:Fin 3))).pair m
  have j := (Fast.const (key (1:Fin 3))).pair (s.backwardT v)
  have l := (Fast.const (key (0:Fin 3))).pair v
  refine (p.branch i (q.branch j l)).change fun x => ?_
  simp only [Scan.lift,decide_eq_true_eq]
  split <;> first | rfl | split <;> rfl

theorem mateT : Maps w (fun x => side (a x) (e x)) (fun x => side (a x) (e x))
    (fun x => Scan.mate (a x) (order (k x)) (order_all (k x))) := by
  constructor
  intro B u j i g t
  have d := s.via j g
  let z (x : B) := Scan.raw (a (j x)) (order (k (j x))) (i x)
  have p := d.rawT t
  have q := d.liftT p
  have m : Fast u (fun x => tok (e (j x)) (Plates.seam (z x))) := by
    unfold tok prod at p
    apply Board.byPairs (right p) (fun l x => tok (e (j x)) (Plates.seam ((z x).1,l)))
    intro l
    fin_cases l <;> exact (left p).pair (Fast.const _)
  have b := sameT (fun x => Source.prod_inj Source.key_inj (d.tokenInj x))
    q (y:=fun x => forget (a (j x)) (i x)) t
  unfold side prod at t
  have c := sameT (fun _ => Source.key_inj) (left t) (y:=fun _ => (1:Fin 3)) (Fast.const _)
  have v := c.branch ((Fast.const (key (2:Fin 3))).pair p) ((Fast.const (key (1:Fin 3))).pair p)
  refine (b.branch (d.liftT m) v).change fun x => ?_
  change _ = prod key (tok (e (j x))) (opposite (a (j x)) (order (k (j x))) (i x))
  simp only [opposite,decide_eq_true_eq,z]
  split <;> first | rfl | split <;> rfl

theorem specialT : Fast w (fun x => Print.wall (a x) (e x) (special (a x))) :=
  (s.back.get s.root).pair (Fast.const (key (1:Fin 4)))

theorem labelT : Maps w (fun x => Print.opt (Print.wall (a x) (e x)))
    (fun x => Print.belt (e x)) (fun x => Scan.label (a x)) := by
  constructor
  intro B u j i g t
  apply Print.optCase (f:=fun x h => Print.belt (e (j x)) (Scan.label (a (j x)) h)) t
  · exact ((s.back.get s.root).via j g).pair (Fast.const (key (2:Fin 4)))
  · exact fun _ _ _ r => r

theorem wallT : Maps w (fun x => Print.opt (Print.wall (a x) (e x)))
    (fun x => side (a x) (e x))
    (fun x => Scan.wall (a x) (order (k x)) (order_all (k x))) := by
  constructor
  intro B u j i g t
  have p := s.labelT.call j i g t
  exact (s.via j g).liftT (z:=fun x => onBelt (Scan.label (a (j x)) (i x))) p
end PinsTime
end Param

end
end VertexMachine
