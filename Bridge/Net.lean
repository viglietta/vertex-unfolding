import SingleCut.Main
import ConvexUnfolding.Nets.Strong.StrongTarget

namespace Bridge
open SingleCut ConvexUnfolding ConvexUnfolding.SectionI.Strong
open Lean.Grind Std

inductive Rule where
  | weak | strict
  deriving Repr, DecidableEq

variable {m : Nat}

def hinges (x : Masks.Mask m) : Complexity.Word := List.ofFn (fun i => !(x i))

@[simp] theorem hingeCount (x : Masks.Mask m) : (hinges x).length = m := by
  simp [hinges]

theorem hingeAt (x : Masks.Mask m) (i : Fin m) :
    (hinges x)[i.val]? = some (!(x i)) := by simp [hinges,i.isLt]

theorem hinges_injective {x y : Masks.Mask m} (h : hinges x = hinges y) : x = y := by
  funext i
  have p := hingeAt x i
  rw [h, hingeAt] at p
  simpa using p.symm

def valid (rule : Rule) (input : Complexity.Word) (a : Masks.Mask m) : Bool :=
  match rule with
  | .weak => BinaryTarget.accepts input (hinges a)
  | .strict => StrongTarget.accepts input (hinges a)

variable (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def Net (rule : Rule) (input : Complexity.Word) (a : Masks.Mask m) : Prop :=
  ∃ M : MaskAdapter.Mesh, BinaryTarget.parseMesh input = some M ∧
    m = M.edges.length ∧ (hinges a).count true + 1 = M.faces.length ∧
    MaskAdapter.MaskConnected M (hinges a) ∧ MaskAdapter.Geometric (K := K) M (hinges a) ∧
    (rule = .strict → StrongTarget.StrongDevelopment (K := K) M (hinges a))

theorem net_iff (rule : Rule) (input : Complexity.Word) (a : Masks.Mask m) :
    valid rule input a = true ↔ Net K rule input a := by
  cases rule with
  | weak =>
    simpa [Net, valid] using
      BinaryTarget.accepts_iff_tree_geometric (K := K) input (hinges a)
  | strict =>
    simpa [Net, valid] using StrongTarget.accepts_iff (K := K) input (hinges a)

theorem same_nets (rule : Rule) (input : Complexity.Word) (a : Masks.Mask m) :
    Net K rule input a ↔ Net Rat rule input a :=
  (net_iff K rule input a).symm.trans (net_iff Rat rule input a)

theorem conditions (rule : Rule) {input : Complexity.Word} {a : Masks.Mask m} :
    (valid rule input a = true → Net K .weak input a) ∧
    (Net K .strict input a → valid rule input a = true) := by
  cases rule with
  | weak =>
    exact ⟨(net_iff K _ _ _).mp, fun h => StrongTarget.accepts_weak input (hinges a)
      ((net_iff K _ _ _).mpr h)⟩
  | strict =>
    exact ⟨fun h => (net_iff K _ _ _).mp (StrongTarget.accepts_weak input (hinges a) h),
      (net_iff K _ _ _).mpr⟩

theorem edge_bound (rule : Rule) {input : Complexity.Word} {a : Masks.Mask m}
    (h : valid rule input a = true) : m ≤ 3 * input.length := by
  obtain ⟨M,p,e,_⟩ := (net_iff Rat _ _ _).mp h
  exact e.symm ▸ BinaryTarget.parseMesh_edge_bound input M p

def connected (rule : Rule) (input : Complexity.Word) (a z : Masks.Mask m) :=
  Decision.decidePath (valid rule input) a z

theorem correct (rule : Rule) (input : Complexity.Word) (a z : Masks.Mask m) :
    connected rule input a z = true ↔ Net K rule input a ∧ Net K rule input z ∧
    Reach (Masks.Step (valid rule input)) a z := by
  rw [connected, Decision.decidePath_iff, net_iff K, net_iff K]

end Bridge
