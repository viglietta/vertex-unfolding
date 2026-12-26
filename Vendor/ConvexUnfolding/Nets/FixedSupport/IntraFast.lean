module

public import ConvexUnfolding.Nets.FixedSupport.CrossCell
public import ConvexUnfolding.Util.FastTable

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Indexed evaluation of the same-cell row checks

`intraOKF` is `intraOK` with every list lookup done through `FastTable.ag`, which the kernel
evaluates in a tree built once per declaration; `intraOKF_eq` proves the two functions equal.
-/

@[expose] public section

namespace ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData

/-- `l[i]?`, looked up in a balanced tree built from `l`. -/
def fl {α : Type} (l : List α) (i : Nat) : Option α :=
  FastTable.get none (FastTable.ofList (l.map some)) i

theorem fl_eq {α : Type} (l : List α) (i : Nat) : fl l i = l[i]? := by
  unfold fl
  rw [FastTable.get_ofList, FastTable.getD_eq, List.getElem?_map]
  cases l[i]? <;> rfl

def recsOfF (vt : List VRec) (js : List Nat) : List (Nat×VRec) :=
  js.filterMap (fun j => (fl vt j).map (fun v => (j,v)))

theorem recsOfF_eq : recsOfF = recsOf := by
  funext vt js
  simp only [recsOfF, recsOf, fl_eq]

def intraOKF (G : CGlob) (vt : List VRec) (ft : List Labels) (fc : List Nat) (cl : List (List Nat))
    (i : Nat) : Bool :=
  match fl ft i,fl fc i with
  | some t,some C =>
    match fl cl C with
    | some js =>
      match fl vt t.1,fl vt t.2.1,fl vt t.2.2 with
      | some a,some b,some c => recRows G (mkPre a b c) t (recsOfF vt js)
      | _,_,_ => false
    | none => false
  | _,_ => false

theorem intraOKF_eq : intraOKF = intraOK := by
  funext G vt ft fc cl i
  simp only [intraOKF, fl_eq, recsOfF_eq]
  rfl

end ConvexUnfolding.SectionH.FixedSupport
