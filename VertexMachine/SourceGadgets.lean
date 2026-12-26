import VertexMachine.SourceVariables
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

abbrev At (w : A → Word) {X : A → Type} (c : (x : A) → X x → Word)
    (q : (x : A) → X x) := Fast w (fun x => c x (q x))

abbrev Equations (w : A → Word) {X : A → Type} (c : (x : A) → X x → Word)
    (es : (x : A) → List (Equation (X x))) := Rows w es (fun x => rowCode (c x))

variable {i j k b r0 t : (x : A) → X x}

theorem oneT (h : At w c i) : At w (fun x => rowCode (c x)) (fun x => .one (i x)) :=
  recT (Bit.const true) (Bit.const false) h h h
theorem addT (h : At w c i) (u : At w c j) (v : At w c k) :
    At w (fun x => rowCode (c x)) (fun x => .add (i x) (j x) (k x)) :=
  recT (Bit.const false) (Bit.const true) h u v
theorem invT (h : At w c i) (u : At w c j) :
    At w (fun x => rowCode (c x)) (fun x => .inv (i x) (j x)) :=
  recT (Bit.const false) (Bit.const false) h u u

open Restrict (Tick SqAux PairAux Aux)

theorem squareT {a : (x : A) → SqAux → X x}
    (p : At w c b) (q : At w c k) (s : At w c i) (t : At w c j)
    (d : ∀ h, At w c (fun x => a x h)) :
    Equations w c (fun x => Restrict.square (b x) (k x) (i x) (j x) (a x)) := by
  unfold Restrict.square
  repeat' first | apply push | apply addT | apply invT | assumption | exact d _ | exact Fast.const _

theorem pairT {a : (x : A) → PairAux → X x}
    (p : At w c b) (q : At w c k) (s : At w c i) (t : At w c j)
    (d : ∀ h, At w c (fun x => a x h)) :
    Equations w c (fun x => Restrict.pair (b x) (k x) (i x) (j x) (a x)) := by
  unfold Restrict.pair
  apply append
  · apply append
    · repeat' first | apply push | apply addT | assumption | exact d _ | exact Fast.const _
    · apply squareT p q (d _) (d _)
      exact fun _ => d _
  · apply squareT p q (d _) (d _)
    exact fun _ => d _

theorem productT {a : (x : A) → Aux → X x}
    (p : At w c b) (q : At w c k) (s : At w c i) (y : At w c j)
    (r : At w c r0) (u : At w c t)
    (d : ∀ h, At w c (fun x => a x h)) :
    Equations w c (fun x => Restrict.product (b x) (k x) (i x) (j x) (r0 x) (t x) (a x)) := by
  unfold Restrict.product
  apply append
  · apply append
    · apply pairT p q s y
      exact fun _ => d _
    · apply pairT p q r u
      exact fun _ => d _
  · repeat' first | apply push | apply addT | exact d _ | exact Fast.const _

end
end VertexMachine.Source
