import VertexMachine.PaintMemory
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

def state {X : Type} (c : X → Word) (g : List X → X → Word) (l : List X) (k : ℕ) :=
  pairWords (rep (l.length-k)) (memory c g (l.drop (l.length-k)))

theorem state_size {X : Type} (c : X → Word) (g : List X → X → Word) (l : List X)
    {n : ℕ} (bound : ∀ t : List X, t.length ≤ l.length → ∀ i, (g t i).length ≤ n) (k : ℕ) :
    (state c g l k).length ≤ 2*l.length+2*(encodeList (l.map c)).length+(2*n+3)*l.length+1 := by
  let a := l.length-k
  have le : (l.drop a).length ≤ l.length := by simp
  have b := memory_size c g (l.drop a) (n:=n) (fun t h => bound t (h.trans le))
  have s := suffix_size c l a
  have m := Nat.mul_le_mul_left (2*n+3) le
  rw [state,pairWords_length,rep,List.length_replicate]
  dsimp only [a] at *
  omega

def back {X : Type} (l : List X) (k : ℕ) (h : k < l.length) : Fin l.length :=
  ⟨l.length-k-1,by omega⟩

theorem rolled {X : Type} (c : X → Word) (g : List X → X → Word) (l : List X)
    (k : ℕ) (h : k < l.length) :
    let i := l.get (back l k h)
    let t := l.drop (l.length-k)
    pairWords (rep (l.length-k-1))
      (pairWords (pairWords (c i) (g (i::t) i)) (memory c g t)) =
      state c g l (k+1) := by
  let d := l.length-k-1
  have y : d < l.length := by unfold d;omega
  have z : d+1=l.length-k := by unfold d;omega
  have e : l.drop d = l.get (back l k h)::l.drop (l.length-k) := by
    rw [List.drop_eq_getElem_cons y,z]
    rfl
  rw [state,← Nat.sub_sub,show l.length-k-1 = d from rfl,e]
  rfl

variable {g : ∀ x, List (X x) → X x → Word}

theorem foldTime [∀ x, DecidableEq (X x)] (xs : Rows w l c) (inj : ∀ x, Function.Injective (c x))
    (law : ∀ x i j, i ≠ j → ∀ t, g x (j::t) i = g x t i)
    (init : Lookup w c (fun x => g x [])) (size : Len w n)
    (bound : ∀ x (t : List (X x)), t.length ≤ (l x).length → ∀ i, (g x t i).length ≤ n x)
    (step : ∀ ⦃B : Type⦄ ⦃u : B → Word⦄ (j : B → A) (i : ∀ x, X (j x)) (t : ∀ x, List (X (j x))),
      Fast u (fun x => w (j x)) → Fast u (fun x => c (j x) (i x)) →
      Rows u t (fun x => c (j x)) → Lookup u (fun x => c (j x)) (fun x => g (j x) (t x)) →
      Fast u (fun x => g (j x) (i x::t x) (i x))) :
    Lookup w c (fun x => g x (l x)) := by
  have count := Rows.size xs
  have budget := (((Len.times 2 count).add (Len.times 2 xs.len)).add
    (((Len.times 2 size).add (Len.const 3)).mul count)).add (Len.const 1)
  let v (x : A) := state (c x) (g x) (l x)
  have start : Fast w (fun x => v x 0) := by
    apply (count.pair (Fast.const [])).change
    intro x
    simp [v,state,memory,history,encodeList]
  have output : Fast w (fun x => v x (l x).length) := by
    apply iterateFor (value:=v) count budget start
    · intro x i _
      rw [rep,List.length_replicate]; exact state_size _ _ _ (bound x) _
    intro B u j k h s r
    let i (x : B) := back (l (j x)) (k x) (h x)
    let y (x : B) := (l (j x)).get (i x)
    let t (x : B) := (l (j x)).drop ((l (j x)).length-k x)
    have z : Len u (fun x => (l (j x)).length-k x) := left r
    have idt := Param.subLen z (Len.const 1)
    have name := Rows.pick (Rows.via xs j s) i idt
    have mem : Fast u (fun x => memory (c (j x)) (g (j x)) (t x)) := right r
    have p := recover mem (fun x => inj (j x)) (fun x => law (j x)) (init.via j s)
    have a := step j y t s name p.1 p.2
    exact (idt.pair ((name.pair a).pair mem)).change fun x => rolled _ _ _ _ (h x)
  have mem : Fast w (fun x => memory (c x) (g x) (l x)) := by
    simpa only [v,state,Nat.sub_self,List.drop_zero] using right output
  exact (recover mem inj law init).2


end
end VertexMachine.Paint
