import VertexMachine.SourceGrid
import VertexDecision.CircuitPlan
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

def slot {T : Type} : (p : Plan T) → p.make.Var → Word
  | .input _, v => Empty.elim v
  | .guess, _ | .unit, _ | .null, _ => []
  | .single p _, v => (v : Option p.make.Var).elim [] (fun i => false :: slot p i)
  | .pair p q _, v => (v : Option (p.make.Var ⊕ q.make.Var)).elim []
    (Sum.elim (fun i => false :: slot p i) (fun i => true :: slot q i))

theorem slot_inj {T : Type} (p : Plan T) : Function.Injective (slot p) := by
  induction p with
  | input => exact fun v => Empty.elim v
  | single a o ih =>
    change Function.Injective (fun v : Option a.make.Var => v.elim ([] : Word)
      (fun i => false :: slot a i))
    rintro (_|i) (_|j) <;> simp [ih.eq_iff]
  | pair a b o ia ib =>
    change Function.Injective (fun v : Option (a.make.Var ⊕ b.make.Var) => v.elim ([] : Word)
      (Sum.elim (fun i => false :: slot a i) (fun i => true :: slot b i)))
    rintro (_|i|i) (_|j|j) <;> simp [ia.eq_iff,ib.eq_iff]
  | _ => intro i j _; exact @Subsingleton.elim Unit _ i j

def wire {k : ℕ} (p : Plan (Fin k)) := sum (key (k:=k)) (slot p)
def pack {k : ℕ} (p : Plan (Fin k)) :=
  pairWords (wire p p.make.out) (pairWords
    (encodeList (p.make.en.names.map (slot p))) (encodeList (p.make.rows.map (gateCode (wire p)))))

abbrev Ready (w : A → Word) {n : A → ℕ} (p : (x : A) → Plan (Fin (n x))) :=
  Fast w (fun x => pack (p x))

theorem outT (p : Ready w P) :
    Fast w (fun x => wire (P x) (P x).make.out) := VertexMachine.left p
theorem slotsT (p : Ready w P) :
    Rows w (fun x => (P x).make.en.names) (fun x => slot (P x)) :=
  VertexMachine.left (VertexMachine.right p)
theorem gatesT (p : Ready w P) :
    Rows w (fun x => (P x).make.rows) (fun x => gateCode (wire (P x))) :=
  VertexMachine.right (VertexMachine.right p)

theorem systemT (v : Len w n) (p : Ready w P) :
    EquationTime w (fun x => (Reduction.translate (P x).make.system).equations) := by
  have t := outT p
  exact translateT (X:=fun x => Fin (n x) ⊕ (P x).make.Var) (c:=fun x => wire (P x))
    (merged (enum v) (slotsT p)) (fun x => sum_inj key_inj (slot_inj (P x)))
    (push (c:=fun x => gateCode (wire (P x))) (i:=fun x => Gate.add (P x).make.out (P x).make.out (P x).make.out)
      (recT (Fast.const [false]) (Fast.const [true]) t t t) (gatesT p))

abbrev CircuitTime (w : A → Word) {n : A → ℕ} (C : ∀ x, Circuit (Fin (n x))) :=
  EquationTime w (fun x => (Reduction.translate (C x).system).equations)

theorem formulaT {f : (x : A) → ETR.Formula (Fin (n x))}
    (v : Len w n) (p : Ready w (fun x => Plan.code (f x))) :
    EquationTime w (fun x => (Reduction.generate (f x)).equations) := by
  have t : CircuitTime w (fun x => (Plan.code (f x)).make) := systemT v p
  have eq : (fun x => (Plan.code (f x)).make) = (fun x => test (f x)) := funext fun _ => Plan.code_ok _
  rw [eq] at t
  exact t

end
end VertexMachine.Source
