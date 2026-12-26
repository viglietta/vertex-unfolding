import VertexDecision.Expanded

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate
open scoped Classical

variable {s : ℝ} {d e : Descriptor}

def narrow (s : ℝ) := s^2/5
def linkSize (s : ℝ) := 9/20*s^2
def plankSize : ℝ := 170*thin
def tagSize (s : ℝ) := 7/10*s

theorem size_order (h : Tiny s) :
    0 < narrow s ∧ narrow s ≤ linkSize s ∧ linkSize s ≤ plankSize ∧ plankSize ≤ 1/8 ∧
    narrow s ≤ tagSize s ∧ tagSize s ≤ 6/5 := by
  unfold narrow linkSize plankSize thin tagSize
  have g := h.1
  have k := h.2
  repeat' apply And.intro
  all_goals nlinarith

def Descriptor.large : Descriptor → Bool
  | .tile .. | .station .. => true
  | _ => false

def specialAt (d : Descriptor) (s : ℝ) (x : V2) :=
  (∃ p c, d.required (peg p (some c)) = true ∧ d.atFlag s (peg p (some c)) = x) ∨
  (d.tip = true ∧ d.apex s = x)

def Descriptor.widthAt (s : ℝ) : Descriptor → ℝ
  | .tile .. | .station .. => 6/5
  | .link => linkSize s
  | .plank _ => plankSize
  | .pendant => 1/8

def Descriptor.budget (d : Descriptor) (s : ℝ) (x : V2) :=
  if d.large then (if specialAt d s x then narrow s else 6/5)
  else if d.tip = true ∧ x = 0 then min (d.widthAt s) plankSize else d.widthAt s

theorem boosted (d : Descriptor) (s : ℝ) (a : d.large = true) : d.widthAt s = 6/5 := by
  cases d <;> first | contradiction | rfl

theorem connected_face {p : Pole} (h : d.bonded p = true) : d.large = true := by
  cases d <;> first | contradiction | rfl

theorem Descriptor.own_allowance (d : Descriptor) (h : Tiny s) (x : V2) :
    d.budget s x ≤ d.widthAt s := by
  rw [budget]
  split
  next g =>
    rw [boosted _ _ g]
    split
    · exact (size_order h).2.2.2.2.1.trans (size_order h).2.2.2.2.2
    · exact le_rfl
  next =>
    split
    · exact min_le_left _ _
    · exact le_rfl

theorem Descriptor.compat_symm (h : d.Compatible e) : e.Compatible d := by
  cases d <;> cases e <;> trivial

theorem lower_bound (h : Tiny s) (d : Descriptor) : narrow s ≤ d.widthAt s := by
  obtain ⟨_,a,b,c,r,t⟩ := size_order h
  cases d with
  | tile _ _ _ _ | station _ _ => exact r.trans t
  | link => exact a
  | plank _ => exact a.trans b
  | pendant => exact a.trans (b.trans c)

theorem end_budget (h : Tiny s) (a : d.Compatible e) (p : d.tip = true) :
    d.budget s (d.apex s) ≤ e.widthAt s := by
  obtain ⟨_,_,b,c,_,_⟩ := size_order h
  by_cases g : d.large = true
  · have k : specialAt d s (d.apex s) := .inr ⟨p,rfl⟩
    rw [Descriptor.budget,ite_eq_left g,ite_eq_left k]
    exact lower_bound h _
  have z : d.apex s = 0 := by cases d <;> first | rfl | contradiction
  rw [Descriptor.budget,ite_eq_right g,ite_eq_left (And.intro p z)]
  have t : (1:ℝ)/8 ≤ 6/5 := by norm_num
  cases e with
  | tile _ _ _ _ | station _ _ => exact (min_le_right _ _).trans (c.trans t)
  | pendant => exact (min_le_right _ _).trans c
  | plank _ => exact min_le_right _ _
  | link =>
    cases d <;> first | contradiction | exact min_le_left _ _

theorem tail_budget (h : Tiny s) (a : d.Compatible e) (p : d.tail = true) :
    d.budget s E ≤ e.widthAt s := by
  apply (d.own_allowance h _).trans
  obtain ⟨_,_,b,c,_,_⟩ := size_order h
  have t : (1:ℝ)/8 ≤ 6/5 := by norm_num
  cases d <;> try contradiction
  all_goals cases e <;> first | contradiction | exact le_rfl | exact b.trans (c.trans t) | exact c.trans t | exact c

theorem paired_allowance (h : Tiny s) {i j : Socket} (a : d.Compatible e) (p : Matched d e i j) :
    d.budget s (d.atFlag s i.flag) ≤ e.widthAt s := by
  have use := p.both
  cases i with
  | face w =>
    cases j with
    | face v =>
      have k : e.bonded v = true := use.2
      have z : d.bonded w = true := use.1
      exact (d.own_allowance h _).trans (le_of_eq ((boosted _ s (connected_face z)).trans
        (boosted _ s (connected_face k)).symm))
    | _ => contradiction
  | tip => exact end_budget h a use.1
  | tail => exact tail_budget h a use.1

theorem Matched.reverse {i j : Socket} (p : Matched d e i j) : Matched e d j i := by
  cases i <;> cases j <;> simp only [Matched] at p ⊢ <;> grind

end VertexDecision.Trace.Build
