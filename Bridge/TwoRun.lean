import Bridge.TwoWrite

namespace Bridge.TwoRows
open Complexity SAT ThreeSAT SingleCut SourceFlip
set_option maxHeartbeats 700000

variable {n : Nat} {I F : CNF} {a b : Assignment} {x y : Assignment}
variable {m l r u d : Bool}

theorem packed (mark : m = true → u = true ∧ l = true ∧ x 1 = true ∧ 1 < n)
    (live : u = true → l = true ∨ r = true)
    (right : r = true → u = true)
    (copy : l = true → r = true → d = true → x = y)
    (init : l = true → u = false → evalCNF (X (pack n x y m l r u d)) I = true)
    (go : l = true → r = true → d = false → evalCNF (X (pack n x y m l r u d)) F = true) :
    Legal n I F (pack n x y m l r u d) := by
  constructor
  · intro h
    obtain ⟨s,t,w,hn⟩ := mark h
    exact ⟨s,t,(packedX n x y m l r u d 1 hn).trans w⟩
  · exact live
  · exact right
  · exact fun _ i hi => (packedX n x y m l r u d i hi).trans (mirrorX n x y m l r u d i hi).symm
  · exact fun _ i hi => (packedY n x y m l r u d i hi).trans (mirrorY n x y m l r u d i hi).symm
  · intro h k s i hi
    have t := copy h k s
    exact (packedX n x y m l r u d i hi).trans
      ((congrFun t i).trans (packedY n x y m l r u d i hi).symm)
  · exact init
  · exact go

abbrev State (n : Nat) (x : Assignment) := pack n x x false true false true false
abbrev Path (n : Nat) (I F : CNF) := Reach (Step (system n I F))

theorem one (p : Legal n I F a) (q : Legal n I F b) (h : Near a b) : Path n I F a b :=
  .single ⟨(valid ..).mpr p,(valid ..).mpr q,h⟩

theorem begin_path (bi : CNFBelow n I) (v : evalCNF x I = true) :
    Path n I F zero (State n x) := by
  have first : Legal n I F (pack n x x false true false false false) := by
    apply packed <;> simp
    exact (evalCNF_agrees bi (packedX n x x false true false false false)).trans v
  refine (empty_write n x x).trans ((one ?_ first ?_).trans (one first ?_ ?_))
  · apply packed <;> simp
  · exact nearby _ _ _ _ _ _ _ _ 1 (by decide)
  · apply packed <;> simp
  · exact nearby _ _ _ _ _ _ _ _ 3 (by decide)

def Next (n : Nat) (F : CNF) (x y : Assignment) : Prop :=
  ∀ v, AgreesBelow n v x → AgreesBelow n (fun i => v (n+i)) y → evalCNF v F = true

theorem advance (go : Next n F x y) :
    Path n I F (State n x) (State n y) := by
  have a0 : Legal n I F (pack n x y false true false true false) := by apply packed <;> simp
  have a1 : Legal n I F (pack n x y false true true true false) := by
    apply packed <;> simp
    exact go _ (packedX n x y false true true true false) (packedY n x y false true true true false)
  have a2 : Legal n I F (pack n x y false false true true false) := by apply packed <;> simp
  have a3 : Legal n I F (pack n x y false false true true true) := by apply packed <;> simp
  have a4 : Legal n I F (pack n y y false false true true true) := by apply packed <;> simp
  have a5 : Legal n I F (pack n y y false true true true true) := by apply packed <;> simp
  have a6 : Legal n I F (pack n y y false true false true true) := by apply packed <;> simp
  have a7 : Legal n I F (State n y) := by apply packed <;> simp
  refine (writeY n x x false y).trans ?_
  refine (one a0 a1 (nearby _ _ _ _ _ _ _ _ 2 (by decide))).trans ?_
  refine (one a1 a2 (nearby _ _ _ _ _ _ _ _ 1 (by decide))).trans ?_
  refine (one a2 a3 (nearby _ _ _ _ _ _ _ _ 4 (by decide))).trans ?_
  refine (writeX n x y true y).trans ?_
  refine (one a4 a5 (nearby _ _ _ _ _ _ _ _ 1 (by decide))).trans ?_
  refine (one a5 a6 (nearby _ _ _ _ _ _ _ _ 2 (by decide))).trans ?_
  exact one a6 a7 (nearby _ _ _ _ _ _ _ _ 4 (by decide))

theorem run (bi : CNFBelow n I) (bf : CNFBelow (2*n) F) (hn : 1 < n)
    (rows : Nat → Assignment) (init : evalCNF (rows 0) I = true)
    (step : ∀ t, Next n F (rows t) (rows (t+1))) (t : Nat) (yes : rows t 1 = true) :
    ∃ z, Reach (Safe (system n I F)) zero z ∧ z 0 = true := by
  have path (j : Nat) : Path n I F zero (State n (rows j)) := by
    induction j with
    | zero => exact begin_path bi init
    | succ j ih => exact ih.trans (advance (step j))
  let z := pack n (rows t) (rows t) true true false true false
  have ok : Legal n I F z := by apply packed <;> simp [yes,hn]
  have endpt : Legal n I F (State n (rows t)) := by apply packed <;> simp
  have all := (path t).trans (one endpt ok (nearby _ _ _ _ _ _ _ _ 0 (by decide)))
  exact ⟨z,Reach.lift id (fun h => .single (safe bi bf h)) all,rfl⟩

end Bridge.TwoRows
