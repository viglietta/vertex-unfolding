import VertexMachine.PaintCore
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

open Cap.Outline

variable {D : A → Type} {bd : ∀ x, D x → Word} {base : ∀ x, D x → Space}
  {j : ∀ x, T x} {sel : ∀ x, Nonroot (j x) → Fin 3}
  {H W : ∀ x, Header (V x) (T x) (P x)}
  {ec : ∀ x, Ordinary (P x) (sel x) → Word}
  {fc : ∀ x, Join (j x) (P x) → Word}
  {R : ∀ x, Recipe (V x) (T x) (P x) (Ordinary (P x) (sel x)) (m x)}
  {depth : A → ℚ} {size : A → ℕ}
  {fix : ∀ x, Join (j x) (P x) → Cap.Triangle (V x) (T x) (P x)}
  {rows : ∀ x, List (GridSweep.Check (Ordinary (P x) (sel x)) (Join (j x) (P x)))}

theorem paintT [∀ x, DecidableEq (Ordinary (P x) (sel x))]
    (r : Len w n) (h : HeaderTime w v t p H) (h' : HeaderTime w v t p W)
    (bot : Lookup w bd (fun x i => Print.xyz (base x i))) (dep : Qval w depth)
    (fixed : Lookup w fc (fun x i => tri (v x) (t x) (p x) (fix x i)))
    (lines : Rows w rows (fun x => check (ec x) (fc x)))
    (a : RecipeTime w v t p ec R) (sz : Len w size) :
    let out := fun x => Scan.paint (n x) (H x) (W x) (base x) (depth x)
      (fix x) (rows x) (R x) (size x)
    Lookup w ec (fun x i => [(out x).order i]) ∧
    Lookup w (fun x => core (v x) (t x) (p x) (ec x) (bd x))
      (fun x i => Print.xyz ((out x).pos i)) := by
  have z := Len.times 20 (r.add (Len.const 1))
  have d := sz.add (Len.const 1)
  have o := switchesT a h z
  have g := tableT a h' z o fixed d
  have start : Ix w (fun x => (⟨0,Nat.succ_pos _⟩ : Fin (size x+1))) := Len.const 0
  have sweep := sweepT g lines a.steps a.inj start
  exact ⟨o,coreT a h' z o d dep sweep bot⟩


end
end VertexMachine.Paint
