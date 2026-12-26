import VertexMachine.Board

open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Array VertexDecision.Trace VertexDecision.Trace.Build VertexDecision.Scan

namespace VertexMachine.Board
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384

variable {A B : Type} {w : A → Word} {n m : A → ℕ} {u : B → Word}

abbrev Job := VertexDecision.Array.Task

def numberPair (i j : ℕ) := pairWords (rep i) (rep j)

def task : Job → Word
  | .unit i => [false,false,false] ++ numberPair i 0
  | .diagonal i j => [false,false,true] ++ numberPair i j
  | .sum i j => [false,true,false] ++ numberPair i j
  | .bar i j b => [true,false,b] ++ numberPair i j

theorem numberPair_inj {i j k l : ℕ} : numberPair i j = numberPair k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    have a := congrArg firstWord h
    have b := congrArg secondWord h
    simp [numberPair,firstWord_pair,secondWord_pair,rep,List.replicate_inj] at a b
    exact ⟨a,b⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem task_inj : Function.Injective task := by
  intro x y h
  cases x <;> cases y <;> simp [task,numberPair_inj] at h ⊢
  all_goals grind

def frames (l : List Job) := encodeList (l.map task)

private theorem next {f g : A → Word} (h : Fast w f) (k : Fast w g) :
    Fast w fun x => pairWords (f x) (g x) := h.pair k

private theorem column {i j : A → ℕ} (tag : Word) (a : Len w i) (b : Len w j) :
    Fast w fun x => tag ++ numberPair (i x) (j x) := (Fast.const tag).cat (a.pair b)

variable {Q : ∀ x, Fin (m x) → Equation (Fin (n x))}

theorem row_tasks (h : EquationTime w Q) :
    Fast (more w m) fun x => frames ((Q x.1 x.2).tasks x.2) := by
  let k := (more w m)
  have r : Len k (fun x => n x.1 + 3*x.2.val) := Len.add (h.columns.lift m) ((idx w m).times 3)
  have p := r.add (Len.const 1)
  have q := r.add (Len.const 2)
  have a := next (column [false,false,false] h.first (Len.const 0)) (Fast.const [])
  have b := next (column [false,false,true] r h.first)
    (next (column [false,false,true] p h.second)
      (next (column [false,false,true] h.third r)
        (next (column [false,true,false] r r) (Fast.const []))))
  have c := next (column [false,false,true] h.first r)
    (next (column [false,false,true] q h.second)
      (next (column [false,true,false] r r)
        (next (column [false,false,true] r p)
          (next (column [false,true,false] p p)
            (next (column [true,false,true] r q)
              (next (column [true,false,false] p q) (Fast.const [])))))))
  apply Fast.change (h.one.branch a (h.add.branch b c))
  intro x
  cases Q x.1 x.2 <;> rfl

theorem tasks (h : EquationTime w Q) : Rows w (fun x => schedule (Q x)) (fun _ => task) := by
  refine (loop h.rows (row_tasks h)).change fun x => ?_
  exact block _ (fun i => (Q x i).tasks i) _

theorem jobTest (h : EquationTime w Q) {j : B → A} (r : Fast u fun x => w (j x))
    {t : B → Job} (p : Fast u fun x => task (t x)) :
    Bit u fun x => decide ((t x) ∈ schedule (Q (j x))) := by
  have test := Rows.any (Rows.via (tasks h) j r)
    (d:=fun x a => decide (task a = task (t x)))
    (fun k _ hw hc => hc.eq (p.via k hw))
  exact test.change fun x => by
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [task_inj.eq_iff,List.any_eq_true]

theorem chosen {m n : ℕ} (Q : Fin m → Equation (Fin n)) (t : Job) :
    VertexDecision.Array.Task.choose Q t.slot = some t ↔ t ∈ schedule Q :=
  ⟨fun h => (VertexDecision.Array.Task.source h).1,VertexDecision.Array.Task.get⟩

end
end VertexMachine.Board
