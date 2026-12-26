import VertexMachine.SourcePlan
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

def inject (side : Bool) (a : Word) :=
  if a.headD false then true :: side :: a.tail else a

theorem injectT (s : Bool) {a : A → Word} (p : Fast w a) :
    Fast w (fun x => inject s (a x)) := by
  apply (p.sign.branch ((Fast.const [true,s]).cat p.tail) p).change
  intro x
  cases ea : a x with
  | nil => rfl
  | cons b y => cases b <;> rfl

theorem injectGate (s : Bool) {g : (x : A) → Gate (X x)}
    (p : Fast w (fun x => gateCode (c x) (g x))) :
    Fast w (fun x => gateCode (inject s ∘ c x) (g x)) := by
  simp only [← gate_eq] at p ⊢
  have h := unpack p
  exact recT h.one h.add (injectT s h.first) (injectT s h.second) (injectT s h.third)

theorem renameCode {T U : Type} (c : U → Word) (f : T → U) (g : Gate T) :
    gateCode c (Gate.rename f g) = gateCode (c ∘ f) g := by
  cases g <;> rfl

theorem liftRows {f : (x : A) → X x → Y x} {g : (x : A) → List (Gate (X x))}
    (s : Bool) (p : Rows w g (fun x => gateCode (c x)))
    (e : ∀ x i, d x (f x i) = inject s (c x i)) :
    Rows w (fun x => (g x).map (Gate.rename (f x))) (fun x => gateCode (d x)) := by
  have h := Rows.transform p (d:=fun x => gateCode (inject s ∘ c x))
    (fun _ _ _ a => injectGate s a)
  apply h.change
  intro x
  simp [List.map_map,Function.comp_def,renameCode,e]

theorem relationT (o : Op) {i j k : (x : A) → X x}
    (p : Fast w (fun x => c x (i x))) (q : Fast w (fun x => c x (j x)))
    (r : Fast w (fun x => c x (k x))) :
    Fast w (fun x => gateCode (c x) (o.rel (i x) (j x) (k x))) := by
  cases o with
  | add => exact recT (Fast.const [false]) (Fast.const [true]) p q r
  | sub => exact recT (Fast.const [false]) (Fast.const [true]) r q p
  | mul => exact recT (Fast.const [false]) (Fast.const [false]) p q r

theorem inputT {i : (x : A) → Fin (n x)} (p : Len w (fun x => (i x).val)) :
    Ready w (fun x => Plan.input (i x)) :=
  ((Fast.const [false]).cat p).pair (Fast.const (pairWords [] []))

theorem nullT : Ready w (fun x => (Plan.null : Plan (Fin (n x)))) :=
  Fast.const (pack (Plan.null : Plan (Fin 0)))
theorem unitT : Ready w (fun x => (Plan.unit : Plan (Fin (n x)))) :=
  Fast.const (pack (Plan.unit : Plan (Fin 0)))
theorem guessT : Ready w (fun x => (Plan.guess : Plan (Fin (n x)))) :=
  Fast.const (pack (Plan.guess : Plan (Fin 0)))


end
end VertexMachine.Source
