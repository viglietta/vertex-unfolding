import VertexMachine.PaintScore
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
variable {a b y : A → Space} {s : A → Bool} {z : A → ℚ}
  {g d0 : A → GridSweep.Triangle} {pa : A → PatchUnit} {o : ∀ x, I x → Bool}
  {i : ∀ x, I x} {N : A → ℕ} {k : ∀ x, Fin (N x)}
variable {G : ∀ x, GridSweep.Data (I x) (J x) (N x)} {tau : ∀ x, I x → Fin (N x)}
  {lines : ∀ x, List (GridSweep.Check (I x) (J x))} {steps : ∀ x, List (I x)}
  {fixed : ∀ x, J x → Cap.Triangle (V x) (T x) (P x)}


theorem allRows (xs : Rows w l c) {s : ∀ x, X x → Bool}
    (h : Lookup w c (fun x i => [s x i])) : Bit w (fun x => (l x).all (s x)) := by
  have t := Rows.any xs (d:=fun x i => !(s x i)) (fun j i u e => bneg (h j i u e))
  apply (bneg t).change
  intro x
  dsimp only
  induction l x with
  | nil => rfl
  | cons a l ih =>
    rw [List.any_cons,List.all_cons]
    cases s x a <;> simp at *
    assumption

theorem firstT (h : GridT w e f G)
    (xs : Rows w lines (fun x => check (e x) (f x)))
    (l : Lookup w e (fun x i => key (tau x i))) (a : Fast w (fun x => e x (i x))) :
    Ix w (fun x => GridSweep.first (G x).score (lines x) (i x) (tau x)) := by
  apply Print.chooseCode (z:=fun x => tau x (i x))
    (p:=fun x => GridSweep.inspect (G x).score (lines x) (i x) (tau x)) (enum h.count) (l.get a)
  intro B u j k s b
  exact allRows (Rows.via xs j s) (scoreT (h.via j s) (l.via j s) (a.via j s) b)

theorem sweepT [∀ x, DecidableEq (I x)] (h : GridT w e f G)
    (xs : Rows w lines (fun x => check (e x) (f x))) (ys : Rows w steps e)
    (inj : ∀ x, Function.Injective (e x)) (b : Ix w k) :
    Lookup w e (fun x i => key (GridSweep.sweep (G x).score (lines x) (k x) (steps x) i)) := by
  apply foldTime (g:=fun x t i => key (GridSweep.sweep (G x).score (lines x) (k x) t i))
    ys inj _ _ h.count
  · intro x t _ i
    rw [key,rep,List.length_replicate]
    exact le_of_lt (Fin.isLt _)
  · intro B u j i t s r y d
    have v := firstT (h.via j s) (Rows.via xs j s) d r
    apply v.change
    intro x
    simp only [GridSweep.sweep,Function.update_self,key]
  · intro x i j h t
    rw [GridSweep.sweep,Function.update_of_ne h]
  · intro B u j i s _
    exact b.via j s

end
end VertexMachine.Paint
