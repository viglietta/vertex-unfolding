import Bridge.NCLWord
import Complexity.ChainThreeSAT

namespace Bridge.SourceFlip
open Complexity SAT ThreeSAT SingleCut

def zero : Assignment := fun _ => false

def heads (F : CNF) : Assignment :=
  fun i => decide ([pos i] ∈ F)

def Near (x y : Assignment) : Prop :=
  ∃ i : Nat, ∀ j, j ≠ i → x j = y j

def Common (F : CNF) (x y : Assignment) : Prop :=
  ∀ c ∈ F, ∃ l ∈ c, evalLiteral x l = true ∧ evalLiteral y l = true

def Safe (F : CNF) (x y : Assignment) : Prop := Near x y ∧ Common F x y

def Step (F : CNF) (x y : Assignment) : Prop :=
  evalCNF x F = true ∧ evalCNF y F = true ∧ Near x y

def Cold (F : CNF) : Prop := ∀ c ∈ F, ∃ i t, c = neg i :: t

end Bridge.SourceFlip
