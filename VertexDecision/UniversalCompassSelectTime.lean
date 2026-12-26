import VertexDecision.UniversalCompassDirectionTime
import VertexDecision.UniversalCompassJudge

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


theorem spinT {p : A → P2} {q : A → ℚ}
    (v : Qval w q) (y : Fast w fun i => xy (p i)) :
    Fast w fun i => xy (spin (q i) (p i)) := by
  have f := powQ v 2
  have den := addQ (constant 1) f
  have c := divQ (subQ (constant 1) f) den
  have s := divQ (mulQ (constant 2) v) den
  exact (subQ (mulQ c (left y)) (mulQ s (right y))).pair
    (addQ (mulQ s (left y)) (mulQ c (right y)))

theorem actionT {p : A → P2} {q : A → Bool × ℚ}
    (v : Fast w fun i => code (q i)) (y : Fast w fun i => xy (p i)) :
    Fast w fun i => xy (spin (q i).2 (signed (q i).1 (p i))) := by
  apply spinT (right v)
  have t : Bit w (fun i => (q i).1) := left v
  refine (t.branch ((negQ (left y)).pair (negQ (right y))) y).change ?_
  intro i
  cases b : (q i).1 <;> rfl

omit [∀ i, DecidableEq (R i)] [∀ i, Fintype (R i)] in
theorem imageT (c : Maps w e (fun _ => xy) C) {q : A → Bool × ℚ}
    (v : Fast w fun i => code (q i)) :
    Maps w e (fun _ => xy) (fun i => imageAt (C i) (q i)) :=
  ⟨fun j x g k => actionT (v.via j g) (c.call j x g k)⟩

omit [∀ i, DecidableEq (R i)] in
theorem poolT (c : Maps w e (fun _ => xy) C) (t : Len w n) (s : Names w e r) :
    Rows w (fun i => pool (order (r i)) (n i) (C i)) (fun _ => code) :=
  Rows.map (f:=fun i => direction (n i) (C i)) (enumerateT s.rows)
    (fun j x v b => directionT (c.via j v) (t.via j v) (j:=x) b)

variable {P : ∀ i, (a i).Ancestry}

theorem pickT (s : PinsTime w pU pK e a r k) (c : Maps w e (fun _ => xy) C) (t : Len w n)
    (root : ∀ i, (P i).root = (a i).owner (a i).root)
    {x : ∀ i, U i} (v : Fast w fun i => pU i (x i)) :
    Fast w fun i => code (pick (order (r i)) (n i) (P i) (C i) (x i)) := by
  apply Print.findCode (poolT c t s.flags) (p:=fun i => wins (P i) (C i) (x i))
    (out:=fun _ q => code (q.getD (false,0))) _ (Fast.const _) (fun _ _ _ h => h)
  intro B d j q g h
  exact localT (s.via j g) (P:=fun i => P (j i)) (fun i => root (j i))
    (c.via j g) (imageT (c.via j g) h) (v.via j g)

theorem resultT (s : PinsTime w pU pK e a r k) (c : Maps w e (fun _ => xy) C) (t : Len w n)
    (root : ∀ i, (P i).root = (a i).owner (a i).root) :
    Maps w e (fun _ => xy) (fun i => result (order (r i)) (n i) (P i) (C i)) := by
  constructor
  intro B d j x g h
  have p := pickT (s.via j g) (c.via j g) (t.via j g)
    (P:=fun i => P (j i)) (fun i => root (j i)) (s.own.call j x g h)
  exact actionT p (c.call j x g h)

end VertexDecision.Universal.Compass
