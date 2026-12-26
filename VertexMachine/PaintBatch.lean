import VertexMachine.PaintScript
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
variable {a b g : A → ℚ} {z : A → Select.Input} {xs : A → List ℚ}
  {s : A → Script} {k : A → Cut}

variable {F : ∀ x, I x → Select.Input} {steps : ∀ x, List (I x)}

theorem bannedT {g : ∀ x, I x → Script} (a : Lookup w e (fun x i => input (F x i)))
    (b : RList w xs) (c : Rows w steps e)
    (d : Lookup w e (fun x i => script (g x i))) :
    RList w (fun x => banned (F x) (xs x) (steps x) (g x)) := by
  apply Source.append b
  apply Source.bind c
  intro B u j i h y
  have p := a j i h y
  have l := d j i h y
  apply Rows.map (f:=fun x => (F (j x) (i x)).mark (g (j x) (i x))) (enum (Len.const 5))
  intro C v k t r s
  have z : Small v t := Small.fin s
  exact z (fun m x => ratWord ((F (j (k x)) (i (k x))).mark (g (j (k x)) (i (k x))) m))
    (fun m => (markT p l m).via k r)

theorem batchT [∀ x, DecidableEq (I x)] (a : Lookup w e (fun x i => input (F x i)))
    (b : RList w xs) (c : Rows w steps e) (inj : ∀ x, Function.Injective (e x)) :
    Lookup w e (fun x i => script (batch (F x) (xs x) (steps x) i)) := by
  have size := Len.times 60 (((Rows.size b).add (Len.times 5 (Rows.size c))).add (Len.const 6))
  apply foldTime (g:=fun x t i => script (batch (F x) (xs x) t i)) c inj _ _ size
  · intro x t h i
    have z := batch_size (F x) (xs x) t i
    omega
  · intro B u j i t r s y d
    have z := bannedT (a.via j r) (Rows.via b j r) y d
    apply (runT (a j i r s) z).change
    intro x
    simp only [batch,Function.update_self]
  · intro x i j h t
    rw [batch,Function.update_of_ne h]
  · intro B u j i h z
    exact runT (a j i h z) (Rows.via b j h)

theorem scriptsT [∀ x, DecidableEq (I x)] {o : ∀ x, I x → Bool}
    (a : RecipeTime w v t p e q) (r : Len w n)
    (b : Lookup w e (fun x i => [o x i])) :
    Lookup w e (fun x i => script ((q x).scripts (n x) (o x) i)) :=
  batchT (extraction a r b) (reservedT a r) a.steps a.inj


end
end VertexMachine.Paint
