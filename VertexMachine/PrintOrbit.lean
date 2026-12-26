import VertexMachine.Paths
import VertexMachine.PrintRank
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


omit [∀ i, DecidableEq (R i)] in
theorem pairRows {n : ℕ} (s : Names w e r) :
    Rows w (fun x => pairs (r x) n) (fun x => prod (e x) key) := by
  let m := (Len.const n).mul s.count
  apply Rows.map (enum m)
  intro B u j i g q
  have b := s.via j g
  have t := Source.crossed b.rows (enum (w:=u) (Len.const n))
  let ok (x : B) (z : R (j x) × Fin n) := decide ((product (r (j x)) z).val = (i x).val)
  let out (x : B) (o : Option (R (j x) × Fin n)) :=
    o.elim [] (prod (e (j x)) key)
  have test := Print.findCode t (p:=ok) (out:=out)
  refine (test ?_ (Fast.const []) (fun _ _ _ p => p)).change fun x => ?_
  · intro C v l z h p
    have d := b.via l h
    have ph : Fast v fun y => pairWords (e (j (l y)) (z y).1) (key (z y).2) := p
    exact eqNat ((d.forward (i:=fun y => (z y).1) (left ph)).add
      (d.count.mul (b:=fun y => (z y).2.val)
        (right ph))) (q.via l h)
  · let xs := Restrict.cross (order (r (j x))) (List.finRange n)
    change out x (xs.find? (ok x)) = _
    cases g' : xs.find? (ok x) with
    | none =>
      let z := (product (r (j x))).symm (i x)
      have mem : z ∈ xs := by simp [xs,Restrict.cross,order_all]
      exact (List.find?_eq_none.mp g' _ mem (by simp [ok,z])).elim
    | some y =>
      have test' := List.find?_some g'
      have v : product (r (j x)) y = i x := Fin.ext (of_decide_eq_true test')
      have f := (Equiv.eq_symm_apply _).mpr v
      exact congrArg (prod (e (j x)) key) f

theorem memberBound {T : Type} (l : List T) (c : T → Word) {i : T} (h : i ∈ l) :
    (c i).length ≤ (encodeList (l.map c)).length := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons,encodeList,SectionF.RegisteredListFold.pairWords_length]
    rcases List.mem_cons.mp h with rfl|v
    · omega
    · have := ih v
      omega

theorem firstStep {T : Type} (f : T → T) (p : T → Bool) (x : T) (n : ℕ) :
    firstHit f p x (n+1) = (if p (firstHit f p x n) then firstHit f p x n
      else f (firstHit f p x n)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases e : p x
    · simpa only [firstHit,e,Bool.false_eq_true,ite_false] using ih (f x)
    · simp only [firstHit,e,ite_true]

namespace PinsTime
variable (s : PinsTime w pU pK e a r k)
include s

omit [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] in
theorem beltRows : Rows w (fun x => pairs (r x) 4) (fun x => Print.belt (e x)) := pairRows s.flags

theorem hubT {z : ∀ x, Token (R x)} (v : Fast w (fun x => prod (e x) key (z x))) :
    Fast w (fun x => prod (e x) key (hub (a x) (order (k x)) (z x))) := by
  unfold prod at v
  have small := Board.byPairs (right v)
  have mask : Small w (fun x => gate (z x)) :=
    small.map (fun i => if i = 0 ∨ i = 4 then (0:Fin 6) else 1)
  let y (x : A) (n : ℕ) :=
    firstHit (hop (a x) (order (k x))) (accepts (a x) (order (k x)) (z x)) (a x).root n
  have step : Fast w (fun x => e x (y x (Fintype.card (R x)))) := by
    refine iterateBounded (value:=fun x n => e x (y x n)) s.flags.count s.flags.rows
      s.root (fun x i => memberBound _ _ (order_all (r x) (y x (i+1)))) ?_
    intro B u j n h q
    let i (b : B) := y (j b) (n b)
    have d := s.via j h
    have f := d.hopT.get (x:=i) q
    have g := (left v).via j h
    have a1 := sameT d.panels (d.own.get (x:=i) q) (d.own.get g)
    have a2 := sameT d.flags.inj (d.along.get (x:=i) q) (d.along.get g)
    have a3 := sameT d.flags.inj f (d.along.get g)
    have t : Bit u (fun b => decide (gate (z (j b)) = 0)) :=
      (mask.post fun i => [decide (i = 0)]).via j h
    have chk : Bit u (fun b => accepts (a (j b)) (order (k (j b))) (z (j b)) (i b)) := by
      refine (t.branch a1 (bor a2 a3)).change fun b => ?_
      simp only [accepts,decide_eq_true_eq,Scan.hop]
      split <;> simp
      rfl
    refine (chk.branch q f).change fun x => ?_
    dsimp only [y,i]
    rw [firstStep]
    split <;> rfl
  exact step.pair (mask.post key)

theorem forwardT {z : ∀ x, Token (R x)} (v : Fast w (fun x => prod (e x) key (z x))) :
    Fast w (fun x => prod (e x) key (forward (a x) (order (k x)) (z x))) := by
  unfold prod at v
  have u := left v
  have p := s.back.get (s.hopT.get u)
  have t := s.along.get u
  apply Board.byPairs (right v) (fun i x => prod (e x) key
    (forward (a x) (order (k x)) ((z x).1,i)))
  intro i
  fin_cases i <;> first | exact u.pair (Fast.const _) | exact p.pair (Fast.const _)
                        | exact t.pair (Fast.const _)

theorem backwardT {z : ∀ x, Token (R x)} (v : Fast w (fun x => prod (e x) key (z x))) :
    Fast w (fun x => prod (e x) key (backward (a x) (order (k x)) (z x))) := by
  unfold prod at v
  have u := left v
  have p := s.back.get (s.hopT.get u)
  have t := s.back.get u
  apply Board.byPairs (right v) (fun i x => prod (e x) key
    (backward (a x) (order (k x)) ((z x).1,i)))
  intro i
  fin_cases i <;> first | exact u.pair (Fast.const _) | exact p.pair (Fast.const _)
                        | exact t.pair (Fast.const _)
end PinsTime
end Param

end
end VertexMachine
