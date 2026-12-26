import VertexMachine.Membership
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

open SectionF.RegisteredIteration

def clip (g : Word → Word) (x : Word) :=
  pairWords (firstWord x) ((g x).take (firstWord x).length)

theorem clip_cost {g : Word → Word} (h : PolyTime g) : PolyTime (iterateWord (clip g)) := by
  refine iterateWord_polyTime _ (Bridge.GateInit.pair_poly firstWord_polyTime
    (Bridge.GateInit.take_poly h firstWord_polyTime)) (fun n => 3*n+1)
    (((PolynomialBound.constant 3).mul PolynomialBound.identity).add
      (PolynomialBound.constant 1)) ?_
  intro L a b m k _
  have size : (firstWord a).length ≤ a.length := by
    cases he : StackPair.decodePair a with
    | none => rw [(projections_malformed a he).1];simp
    | some t =>
      obtain ⟨x,y⟩ := t
      have eq := (StackPair.decodePair_eq_some_iff a x y).mp he
      subst a
      rw [firstWord_pair,pairWords_length];omega
  have stable (n : ℕ) : firstWord (iter (clip g) n a) = firstWord a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iter_succ_outer,clip,firstWord_pair,ih]
  cases k with
  | zero => change a.length ≤ _; omega
  | succ k => rw [iter_succ_outer,clip,pairWords_length,stable,List.length_take];omega

variable {A : Type} {w : A → Word} {n : A → ℕ}

theorem iterateBounded {value : A → ℕ → Word} {budget : A → Word}
    (count : Len w n) (limit : Fast w budget) (start : Fast w (fun x => value x 0))
    (size : ∀ x i, (value x (i+1)).length ≤ (budget x).length)
    (step : ∀ {B : Type} {u : B → Word} (j : B → A) (k : B → ℕ),
      Fast u (fun x => w (j x)) → Fast u (fun x => value (j x) (k x)) →
      Fast u (fun x => value (j x) (k x+1))) :
    Fast w fun x => value x (n x) := by
  let ctx (x : A) := pairWords (w x) (budget x)
  let frame (x : A) (i : ℕ) := pairWords (ctx x) (value x i)
  let codes (p : A × ℕ) := frame p.1 p.2
  have q : Fast codes codes := Fast.self _
  obtain ⟨g,p,e⟩ := step (u:=codes) Prod.fst Prod.snd (left (left q)) (right q)
  have run (x : A) (k : ℕ) : iter (clip g) k (frame x 0) = frame x k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iter_succ_outer,ih,clip,show g (frame x k) = value x (k+1) from e (x,k)]
      unfold frame
      rw [firstWord_pair,List.take_of_length_le (by
        unfold ctx;rw [pairWords_length];have := size x k;omega)]
  have t := (((((Fast.self w).pair limit).pair start).pair count).call (clip_cost p)).call
    secondWord_polyTime
  refine t.change fun x => ?_
  rw [iterateWord_pair,show (rep (n x)).length = n x from List.length_replicate]
  change secondWord (iter (clip g) (n x) (frame x 0)) = _
  rw [run]
  unfold frame
  rw [secondWord_pair]

theorem filter_budget {X : Type} (xs : List X) (e : X → Word) (f : X → Bool) :
    (encodeList ((xs.filter f).map e)).length ≤ (encodeList (xs.map e)).length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases eq : f x <;>
      simp only [List.filter_cons,eq,Bool.false_eq_true,ite_false,ite_true,List.map_cons,
        encodeList,pairWords_length] <;> omega

variable {p q : A → Bool}
theorem logic (op : Bool → Bool → Bool) (a : Bit w p) (b : Bit w q) :
    Bit w fun x => op (p x) (q x) := by
  obtain ⟨f,ft,fe⟩ := a
  obtain ⟨g,gt,ge⟩ := b
  exact ⟨_,Bridge.GateInit.bool_poly op ft gt,fun x => by rw [fe,ge];rfl⟩

theorem band (a : Bit w p) (b : Bit w q) : Bit w fun x => p x && q x :=
  logic (· && ·) a b
theorem bor (a : Bit w p) (b : Bit w q) : Bit w fun x => p x || q x :=
  logic (· || ·) a b
theorem bneg (a : Bit w p) : Bit w fun x => !(p x) :=
  logic (fun t _ => !t) a a

end
end VertexMachine
