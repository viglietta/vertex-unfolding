import Bridge.SourceFlip

namespace Bridge.TwoRows
open Complexity SAT ThreeSAT SingleCut SourceFlip
set_option maxHeartbeats 700000

def X (a : Assignment) : Assignment := fun i => a (5+i)
def Y (n : Nat) (a : Assignment) : Assignment := fun i => a (5+(n+i))

def controls : CNF :=
  [[neg 0, pos 3], [neg 0, pos 1], [neg 0, pos 6],
   [neg 3, pos 1, pos 2], [neg 2, pos 3]]

def tie (g : Clause) (x y : Nat) : CNF :=
  [g ++ [neg x,pos y], g ++ [neg y,pos x]]

def locks (n i : Nat) : CNF :=
  tie [neg 1] (5+i) (5+(2*n+i)) ++
  tie [neg 2] (5+(n+i)) (5+(3*n+i)) ++
  tie [neg 1,neg 2,neg 4] (5+i) (5+(n+i))

def shift (l : Literal) : Literal := ⟨5+l.var,l.positive⟩
def guarded (g : Clause) (F : CNF) : CNF := F.map fun c => g ++ c.map shift

def system (n : Nat) (I F : CNF) : CNF :=
  controls ++ ((List.range n).reverse.flatMap (locks n)) ++
  guarded [neg 1,pos 3] I ++ guarded [neg 1,neg 2,pos 4] F

structure Legal (n : Nat) (I F : CNF) (a : Assignment) : Prop where
  mark : a 0 = true → a 3 = true ∧ a 1 = true ∧ a 6 = true
  live : a 3 = true → a 1 = true ∨ a 2 = true
  right : a 2 = true → a 3 = true
  xlock : a 1 = true → ∀ i, i < n → X a i = a (5+(2*n+i))
  ylock : a 2 = true → ∀ i, i < n → Y n a i = a (5+(3*n+i))
  copy : a 1 = true → a 2 = true → a 4 = true → ∀ i, i < n → X a i = Y n a i
  init : a 1 = true → a 3 = false → evalCNF (X a) I = true
  step : a 1 = true → a 2 = true → a 4 = false → evalCNF (X a) F = true

theorem guarded_ok (a : Assignment) (g : Clause) (F : CNF) :
    evalCNF a (guarded g F) = true ↔
      (evalClause a g = false → evalCNF (X a) F = true) := by
  have e (c : Clause) : evalClause a (c.map shift) = evalClause (X a) c := by
    induction c with
    | nil => rfl
    | cons l c ih =>
      simp only [List.map_cons,evalClause_cons,ih]
      rfl
  cases h : evalClause a g <;>
    simp [guarded,evalCNF,List.all_map,Function.comp_def,evalClause_append,h,e]

theorem tie_ok (a : Assignment) (g : Clause) (i j : Nat) :
    evalCNF a (tie g i j) = true ↔ (evalClause a g = false → a i = a j) := by
  simp only [tie,evalCNF_cons,evalClause_append,evalClause_cons,eval_pos,eval_neg,evalClause_nil,evalCNF_nil]
  cases evalClause a g <;> cases a i <;> cases a j <;> decide

theorem valid (n : Nat) (I F : CNF) (a : Assignment) :
    evalCNF a (system n I F) = true ↔ Legal n I F a := by
  have loop : evalCNF a ((List.range n).reverse.flatMap (locks n)) = true ↔
      ∀ i, i < n → evalCNF a (locks n i) = true := by
    simp [evalCNF,List.all_eq_true]
  simp only [system,evalCNF_append,Bool.and_eq_true,loop,guarded_ok]
  simp [controls,locks,evalCNF_append,tie_ok]
  constructor
  · rintro ⟨⟨⟨h,l⟩,j⟩,f⟩
    constructor
    · grind
    · grind
    · grind
    · intro u i hi
      have := l i hi
      unfold X
      grind
    · intro u i hi
      have := l i hi
      unfold Y
      grind
    · intro u v w i hi
      have := l i hi
      unfold X Y
      grind
    · grind
    · grind
  · rintro ⟨m,l,r,x,y,c,u,v⟩
    unfold X Y at *
    refine ⟨⟨⟨?_,fun i hi => ?_⟩,?_⟩,?_⟩ <;> grind

theorem cold (n : Nat) (I F : CNF) : Cold (system n I F) := by
  intro c hc
  simp only [system,guarded,List.mem_append,List.mem_flatMap,List.mem_map] at hc
  rcases hc with (((h|⟨i,_,h⟩)|⟨_,_,rfl⟩)|⟨_,_,rfl⟩)
  · simp [controls] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,_,rfl⟩
  · simp [locks,tie] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,_,rfl⟩
  · exact ⟨_,_,rfl⟩
  · exact ⟨_,_,rfl⟩

end Bridge.TwoRows
