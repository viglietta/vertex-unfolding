import VertexDecision.DiskSection

noncomputable section
namespace VertexDecision.DiskSection.Trim
open Flare

abbrev Index := Fin 26

def next (i : Index) : Index := i+1

def cutAt (g : Fin 3) : ℕ := if g = 0 then 4 else if g = 2 then 12 else 22

def keep (g : Fin 3) (i : Index) : DiskSection.Index :=
  ⟨if i.val < cutAt g then i.val else i.val+2, by split <;> omega⟩

def node (g : Fin 3) (i : Index) : Node := DiskSection.node (keep g i)

def axis (g : Fin 3) (i : Index) : Axis :=
  let n := (node g i).axis
  if i.val+1 = cutAt g then {n with x := 3*n.x} else n

def vertex (g : Fin 3) (v h : ℝ) (i : Index) := (node g i).xy v h

def line (g : Fin 3) (i j : Index) : Axis := DiskSection.line (keep g i) (keep g j)

def earlier (g : Fin 3) (n : Axis) (i j : Index) : Bool :=
  let a := score n (node g i)
  let b := score n (node g (next i))
  let c := score n (node g j)
  let d := score n (node g (next j))
  a.below c && a.below d && b.below c && b.below d

def pair (g : Fin 3) (i j : Index) : Bool :=
  decide (j.val ≤ i.val+1) || decide (i=0 ∧ j=25) ||
    earlier g (line g i j) i j || earlier g (line g i j) j i

def corner (g : Fin 3) (i : Index) : Bool :=
  let n := axis g i
  let u := score n (node g i)
  let v := score n (node g (next i))
  let w := score n (node g (next (next i)))
  let r := score ⟨1,0,0⟩ (node g i)
  let s := score ⟨1,0,0⟩ (node g (next i))
  decide (u = v) && (u.below w || w.below u) && (r.below s || s.below r)

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

theorem corners : ∀ g i, corner g i = true := by decide

private theorem zero : ∀ i j, pair 0 i j = true := by decide
private theorem one : ∀ i j, pair 1 i j = true := by decide
private theorem two : ∀ i j, pair 2 i j = true := by decide

theorem pairs : ∀ g i j, pair g i j = true := by
  intro g
  have casesG : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases casesG g with rfl|rfl|rfl
  · exact zero
  · exact one
  exact two

end VertexDecision.DiskSection.Trim
