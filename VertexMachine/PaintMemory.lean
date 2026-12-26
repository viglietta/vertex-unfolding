import VertexMachine.PaintInterface
open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision Cap Cap.Patch Cap.Patch.Select
namespace VertexMachine.Paint
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384
open Board (sum prod Small)
open Param (XY constant)
variable {A B : Type} {w : A → Word} {u : B → Word}
  {X Y : A → Type} {c : (x : A) → X x → Word} {d : (x : A) → Y x → Word}
  {l : (x : A) → List (X x)} {r : (x : A) → List (Y x)} {m n : A → ℕ}
  {V T P I J : A → Type}
  {v : ∀ x, V x → Word} {t : ∀ x, T x → Word} {p : ∀ x, P x → Word}
  {e : ∀ x, I x → Word} {f : ∀ x, J x → Word}
  {q : ∀ x, Recipe (V x) (T x) (P x) (I x) (m x)} {h : ∀ x, Header (V x) (T x) (P x)}

def history {X : Type} (g : List X → X → Word) : List X → List (X × Word)
  | [] => []
  | i::zs => (i,g (i::zs) i)::history g zs

theorem history_keys {X : Type} (g : List X → X → Word) (l : List X) :
    (history g l).map Prod.fst = l := by
  induction l with
  | nil => rfl
  | cons i zs ih => rw [history,List.map_cons,ih]

def memory {X : Type} (c : X → Word) (g : List X → X → Word) (l : List X) :=
  encodeList ((history g l).map (prod c id))

theorem memory_size {X : Type} (c : X → Word) (g : List X → X → Word) (l : List X)
    {n : ℕ} (bound : ∀ t : List X, t.length ≤ l.length → ∀ i, (g t i).length ≤ n) :
    (memory c g l).length ≤ 2*(encodeList (l.map c)).length+(2*n+3)*l.length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i zs ih =>
    have h := ih (fun t k => bound t (Nat.le_trans k (Nat.le_succ _)))
    have b := bound (i::zs) le_rfl i
    change (pairWords (pairWords (c i) (g (i::zs) i)) (memory c g zs)).length ≤
      2*(pairWords (c i) (encodeList (zs.map c))).length+(2*n+3)*(zs.length+1)
    rw [pairWords_length,pairWords_length,pairWords_length,mul_add (2*n+3),mul_one]
    omega

theorem suffix_size {X : Type} (c : X → Word) (l : List X) (k : ℕ) :
    (encodeList ((l.drop k).map c)).length ≤ (encodeList (l.map c)).length := by
  induction l generalizing k with
  | nil => simp
  | cons i zs ih =>
    cases k with
    | zero => exact le_rfl
    | succ k =>
      apply (ih k).trans
      change _ ≤ (pairWords (c i) (encodeList (zs.map c))).length
      rw [pairWords_length];omega

def entry {X : Type} (d : Word) (a : Option (X × Word)) :=
  match a with | some p => p.2 | none => d

theorem history_query {X : Type} [DecidableEq X] (g : List X → X → Word) (l : List X)
    (law : ∀ i j, i ≠ j → ∀ t, g (j::t) i = g t i) (i : X) :
    entry (g [] i) ((history g l).find? (fun a => decide (i=a.1))) = g l i := by
  induction l with
  | nil => rfl
  | cons j zs ih =>
    by_cases h : i=j
    · subst j; simp [history,entry]
    · simpa only [history,List.find?,h,decide_false,Bool.false_eq_true,ite_false,law i j h] using ih

variable {g : ∀ x, List (X x) → X x → Word}

theorem recover [∀ x, DecidableEq (X x)] (s : Fast w (fun x => memory (c x) (g x) (l x)))
    (inj : ∀ x, Function.Injective (c x))
    (law : ∀ x i j, i ≠ j → ∀ t, g x (j::t) i = g x t i)
    (init : Lookup w c (fun x => g x [])) :
    Rows w l c ∧ Lookup w c (fun x => g x (l x)) := by
  have b : Rows w (fun x => history (g x) (l x)) (fun x => prod (c x) id) := s
  constructor
  · have t := Rows.map (f:=fun x (i : X x × Word) => i.1) (d:=c) b (fun _ _ _ e => left e)
    simp only [history_keys] at t
    exact t
  intro B u j i h e
  have y := Print.findCode (Rows.via b j h)
    (p:=fun x y => decide (i x=y.1)) (out:=fun x => entry (g (j x) [] (i x)))
    (fun k r d a => ((e.via k d).eq (left a)).change fun x => by simp [(inj _).eq_iff])
    (init j i h e) (fun _ _ _ a => right a)
  exact y.change fun x => history_query (g (j x)) (l (j x)) (law (j x)) (i x)

end
end VertexMachine.Paint
