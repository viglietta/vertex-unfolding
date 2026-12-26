import VertexMachine.SourceSize
import VertexMachine.Iteration
import VertexMachine.Parse
open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Array VertexDecision.RealSystem
namespace VertexMachine.Source
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384
variable {A B : Type} {w : A → Word} {u : B → Word}
  {X Y : A → Type} {c : (x : A) → X x → Word} {d : (x : A) → Y x → Word}
  {l : (x : A) → List (X x)} {r : (x : A) → List (Y x)} {m n : A → ℕ}

open Circuit
open Board (sum)
variable {P Q : (x : A) → Plan (Fin (n x))}

theorem len_sub (h : Len w m) (e : Len w n) : Len w (fun x => m x-n x) := by
  apply (h.drop e).change
  intro x; simp [rep]

theorem len_min (h : Len w m) (e : Len w n) : Len w (fun x => min (m x) (n x)) := by
  apply (h.take e).change
  intro x; simp [rep,min_comm]

theorem low_bit {i k : ℕ} (z : ℕ) (h : i < k) :
    ((Binary.low k z).drop i).headD false = decide ((z / 2^i)%2 = 1) := by
  induction k generalizing i z with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [Binary.low]
    | succ i =>
      rw [Binary.low,List.drop_succ_cons,ih _ (by omega),Nat.div_div_eq_div_mul,pow_succ']
      
def literalFrame (n z k : ℕ) :=
  pairWords (rep k) (pairWords [decide (z / 2^k = 0)] (pack (Plan.literal (z / 2^k) : Plan (Fin n))))

theorem literal_step {z k : A → ℕ}
    (l : Fast w (fun x => Binary.low ((z x).log2+1) (z x)))
    (b : ∀ x, k x ≤ (z x).log2+1)
    (p : Fast w (fun x => literalFrame (n x) (z x) (k x))) :
    Fast w (fun x => literalFrame (n x) (z x) (k x-1)) := by
  have f : Len w k := VertexMachine.left p
  have j := len_sub f (Len.const 1)
  have s : Bit w (fun x => decide (z x / 2^(k x) = 0)) :=
    VertexMachine.left (VertexMachine.right p)
  have v : Ready w (fun x => (Plan.literal (z x / 2^(k x)) : Plan (Fin (n x)))) :=
    VertexMachine.right (VertexMachine.right p)
  have t := singleT .add v
  have digit := (l.drop j).sign
  have a := digit.branch (pairT' .add t unitT) (s.branch v t)
  let r := j.pair ((band s (bneg digit)).pair a)
  apply ((eqNat f (Len.const 0)).branch p r).change
  intro x
  by_cases hk : k x = 0
  · simp [hk]
  have bit := low_bit (i:=k x-1) (k:=(z x).log2+1) (z x) (by have := b x; omega)
  have zz : z x / 2^(k x-1) / 2 = z x / 2^(k x) := by
    rw [Nat.div_div_eq_div_mul,← pow_succ,Nat.sub_add_cancel (by omega)]
  unfold literalFrame
  simp only [hk,bit,decide_eq_true_eq,ite_false]
  generalize z x / 2^(k x) = a at *
  generalize z x / 2^(k x-1) = b at *
  by_cases hb : b = 0
  · have ha : a = 0 := by omega
    simp [ha,hb]
  have eq : (Plan.literal b : Plan (Fin (n x))) =
      if b%2 = 0 then .single (Plan.literal a) .add
      else .pair (.single (Plan.literal a) .add) .unit .add := by
    rw [Plan.literal, dite_eq_right hb,zz]
  have bc : b%2 = 0 ∨ b%2 = 1 := by omega
  rcases bc with he|he
  · have ha : a ≠ 0 := by omega
    simp [eq,hb,ha,he]
  · simp [eq,hb,he]



theorem literalT {z : A → ℕ} (a : Len w n)
    (b : Fast w (fun x => Binary.number (z x))) :
    Ready w (fun x => (Plan.literal (z x) : Plan (Fin (n x)))) := by
  let d (x : A) := (z x).log2 + 1
  let v (x : A) (i : ℕ) := literalFrame (n x) (z x) (d x-i)
  have q : Len w d := headLen (r:=fun x => Binary.low (d x) (z x)) b
  have u := unhead_fast b
  simp only [Binary.number,unhead_eq] at u
  have start : Fast w (fun x => v x 0) := by
    apply (q.pair ((Fast.const [true]).pair (nullT (w:=w) (n:=n)))).change
    intro x
    have e : z x / 2^(d x) = 0 := Nat.div_eq_of_lt Nat.lt_log2_self
    simp only [v,literalFrame,Nat.sub_zero,e]
    rw [Plan.literal]
    rfl
  have k := (a.add (((Len.times 6 q).add (Len.const 2)).add (Len.const 1)))
  have lim := (Len.times 2 q).add ((Len.const 4).add (Len.times 40 (k.mul k)))
  have size : ∀ x i, (v x (i+1)).length ≤ (rep (2*d x+(4+40*((n x+(6*d x+2+1))*
      (n x+(6*d x+2+1)))))).length := by
    intro x i
    let y := z x / 2^(d x-(i+1))
    have e : y < 2^(d x) := lt_of_le_of_lt (Nat.div_le_self _ _) Nat.lt_log2_self
    have m : (Plan.literal y : Plan (Fin (n x))).make.cost ≤ 6*d x+2 := by
      rw [Plan.literal_ok,Nat.add_comm _ 2]; exact number_cost _ _ e
    have t := pack_size _ m
    unfold v
    rw [literalFrame,pairWords_length,pairWords_length]
    simp only [rep,List.length_replicate,List.length_singleton]
    dsimp only [y] at t
    rw [← Nat.add_assoc (n x) (6*d x+2) 1,← Nat.mul_assoc 40]
    omega
  have step : ∀ {B : Type} {r : B → Word} (j : B → A) (i : B → ℕ),
      Fast r (fun x => w (j x)) → Fast r (fun x => v (j x) (i x)) →
      Fast r (fun x => v (j x) (i x+1)) := by
    intro B r j i s h
    apply (literal_step (n:=fun x => n (j x)) (k:=fun x => d (j x)-i x) (z:=fun x => z (j x))
      (u.via j s) (fun _ => Nat.sub_le _ _) h).change
    intro x
    simp only [v,Nat.sub_sub]
  have t := iterateBounded (value:=v) q lim start size step
  refine (VertexMachine.right (VertexMachine.right t)).change fun x => ?_
  simp

theorem signedT {z : A → ℤ} (a : Len w n)
    (b : Fast w (fun x => Binary.integer (z x))) :
    Ready w (fun x => (Plan.signed (z x) : Plan (Fin (n x)))) := by
  have t := literalT (n:=n) (z:=fun x => (z x).natAbs) a b.tail
  apply (b.sign.branch (pairT' .sub nullT t) t).change
  intro x
  cases he : z x <;> simp [he,Binary.integer,Plan.signed]

end
end VertexMachine.Source
