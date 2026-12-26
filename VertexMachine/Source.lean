import VertexMachine.SourceBudget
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

open ETR
variable {t r : (x : A) → Term (Fin (n x))} {f g : (x : A) → Formula (Fin (n x))}
  {z : A → ℤ} {v : A → Word} {b : A → Bool}

open Binary (Input sentence reject parse)

def decode (s : Word) : Input :=
  let n := Bloom.Search.Binary.count s
  let v := unhead s
  ⟨n,(chart n v v.length 0).2⟩

theorem decode_ok (f : Input) : decode (sentence f.2) = f := by
  rcases f with ⟨n,f⟩
  have a : Bloom.Search.Binary.count (Binary.unary n ++ Binary.body f) = n :=
    Bloom.Search.Binary.count_unary _ _
  simp only [decode,sentence,unhead_eq]
  rw [a]
  have t := chartFo f (s:=Binary.body f) (r:=[]) (i:=0) (by simp) (Binary.body_size f).1
  rw [t]

theorem parse_eq (v : Word) :
    parse v = if sentence (decode v).2 = v then decode v else reject := by
  split
  · rename_i e
    exact (congrArg parse e.symm).trans (Binary.input_ok (decode v))
  · rename_i e
    rcases Binary.parse_cases v with h|h
    · exact h
    · have d : decode v = parse v := (congrArg decode h.symm).trans (decode_ok _)
      exact (e (by rw [d,h])).elim

def inputCode (a : Input) := pairWords (rep a.1) (fo a.2)

theorem decodeT : Fast id (fun x => inputCode (decode x)) := by
  have a := Fast.self (id : Word → Word)
  exact a.tally.pair (evaluateT a.tally (unhead_fast a))

theorem parseT : Fast id (fun x => inputCode (parse x)) := by
  have a : Len (id : Word → Word) (fun x => (decode x).1) := VertexMachine.left decodeT
  have b : FRead (id : Word → Word) (fun x => (decode x).2) := VertexMachine.right decodeT
  have p : Fast id (fun x => sentence (decode x).2) := a.code.cat (foWord b)
  apply ((p.eq (Fast.self id)).branch decodeT (Fast.const (inputCode reject))).change
  intro x
  simp only [id_eq,parse_eq,decide_eq_true_eq]
  split <;> rfl

theorem parseVarsT : Len id (fun x => (parse x).1) := VertexMachine.left parseT
theorem parseBodyT : FRead id (fun x => (parse x).2) := VertexMachine.right parseT

theorem inputLengthT : Len id (fun x => inputLength (parse x).2) :=
  changeNat ((parseVarsT.add (foMass parseBodyT)).add (Len.const 1))
    (fun _ => by simp only [inputLength,Circuit.length,Fintype.card_fin])

theorem generateT : EquationTime id (fun x => (Reduction.generate (parse x).2).equations) :=
  formulaT parseVarsT (foPlan parseBodyT)


end
end VertexMachine.Source
