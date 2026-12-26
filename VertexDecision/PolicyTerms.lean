import VertexDecision.PolicyGroups

namespace VertexDecision.PolicyPrint
open Flare Variants ETR

abbrev Vars (F V : Type) := ContactOptions.Printer.Vars F V ⊕ (F × V) ⊕ F
abbrev Atom (F V : Type) := Term (Vars F V)
abbrev Clause (F V : Type) := Formula (Vars F V)
abbrev Vector (F V : Type) := Atom F V × Atom F V

variable {F V : Type}

def code (a : F) (v : V) : Atom F V := .var (.inr (.inl (a,v)))
def depth (a : F) : Atom F V := .var (.inr (.inr a))
def pt (a : F) (v : V) : Vector F V :=
  (.var (.inl (.inl (.inl (a,v,false)))),.var (.inl (.inl (.inl (a,v,true)))))

def sub (a b : Vector F V) : Vector F V := (.sub a.1 b.1,.sub a.2 b.2)
def add (a b : Vector F V) : Vector F V := (.add a.1 b.1,.add a.2 b.2)
def det (a b : Vector F V) : Atom F V := .sub (.mul a.1 b.2) (.mul a.2 b.1)

def direction (d : Frame F V) (v : V) (a : F) : Vector F V :=
  let (i,j) := d.nextTo a v
  add (sub (pt a i) (pt a v)) (sub (pt a j) (pt a v))

def oriented (d : Frame F V) (a : F) : Clause F V :=
  let (i,j,k) := d.triple a
  .lt (.int 0) (det (sub (pt a j) (pt a i)) (sub (pt a k) (pt a i)))

def major (a b c : Clause F V) : Clause F V :=
  .or (.and a b) (.and (.or a b) c)

def positive (a b : Vector F V) : Clause F V := .lt (.int 0) (det a b)
def nonpos (a b : Vector F V) : Clause F V := .le (det a b) (.int 0)

def ccw (a b c : Vector F V) : Clause F V :=
  major (positive a b) (positive b c) (positive c a)

def ifTurns (a b c : Vector F V) (p : Clause F V) : Clause F V :=
  .or (major (nonpos a b) (nonpos b c) (nonpos c a)) p

def together (v : V) (a b : F) : Clause F V := .eq (code a v) (code b v)

def samePoint (a b : Vector F V) : Clause F V :=
  .and (.eq a.1 b.1) (.eq a.2 b.2)

def ifEqual (a b : Atom F V) (p : Clause F V) : Clause F V :=
  .or (.lt a b) (.or (.lt b a) p)

def ifTogether (v : V) (a b : F) (p : Clause F V) : Clause F V :=
  ifEqual (code a v) (code b v) p

def ifSame (a b : Vector F V) (p : Clause F V) : Clause F V :=
  ifEqual a.1 b.1 (ifEqual a.2 b.2 p)

def testIf (h : Prop) [Decidable h] (f : Unit → Clause F V) : Clause F V :=
  if h then f () else .const true

noncomputable section

variable (w : Vars F V → ℝ)

def xy (w : Vars F V → ℝ) := ContactOptions.Printer.coords (w ∘ Sum.inl)
def key (w : Vars F V → ℝ) (a : F) (v : V) := w (.inr (.inl (a,v)))
def rank (w : Vars F V → ℝ) (a : F) := w (.inr (.inr a))
def vec (w : Vars F V → ℝ) (x : Vector F V) : V2 := (x.1.eval w,x.2.eval w)

theorem vec_pt (a : F) (v : V) : vec w (pt a v) = xy w a v := rfl

theorem eval_direction (d : Frame F V) (v : V) (a : F) :
    vec w (direction d v a) = ray d (xy w) v a := rfl

theorem eval_oriented (d : Frame F V) (a : F) :
    (oriented d a).eval w ↔
      (let (i,j,k) := d.triple a
       0 < Plane.det (xy w a j - xy w a i) (xy w a k - xy w a i)) := by
  simp only [oriented,Formula.eval,Term.eval,Int.cast_zero]
  rfl

theorem eval_major (a b c : Clause F V) :
    (major a b c).eval w ↔
      (a.eval w ∧ b.eval w) ∨ (b.eval w ∧ c.eval w) ∨ (c.eval w ∧ a.eval w) := by
  simp only [major,Formula.eval]
  tauto

theorem eval_positive (a b : Vector F V) :
    (positive a b).eval w ↔ 0 < Plane.det (vec w a) (vec w b) := by
  simp only [positive,Formula.eval,Term.eval,Int.cast_zero]
  rfl

theorem eval_nonpos (a b : Vector F V) :
    (nonpos a b).eval w ↔ ¬0 < Plane.det (vec w a) (vec w b) := by
  simp only [nonpos,Formula.eval,Term.eval,Int.cast_zero,not_lt]
  rfl

theorem eval_ccw (a b c : Vector F V) :
    (ccw a b c).eval w ↔ SectorOrder.CCW (vec w a) (vec w b) (vec w c) := by
  simp only [ccw,eval_major,eval_positive,SectorOrder.CCW]

theorem eval_ifTurns (a b c : Vector F V) (p : Clause F V) :
    (ifTurns a b c p).eval w ↔
    (SectorOrder.CCW (vec w a) (vec w b) (vec w c) → p.eval w) := by
  simp only [ifTurns,Formula.eval,eval_major,eval_nonpos,SectorOrder.CCW]
  tauto

theorem eval_together (v : V) (a b : F) :
    (together v a b).eval w ↔ key w a v = key w b v := Iff.rfl

theorem eval_samePoint (a b : Vector F V) :
    (samePoint a b).eval w ↔ vec w a = vec w b := by
  simp only [samePoint,Formula.eval,vec,Prod.mk.injEq]

theorem eval_ifEqual (a b : Atom F V) (p : Clause F V) :
    (ifEqual a b p).eval w ↔ (a.eval w = b.eval w → p.eval w) := by
  simp only [ifEqual,Formula.eval]
  rcases lt_trichotomy (a.eval w) (b.eval w) with h|h|h
  · exact iff_of_true (.inl h) (fun e => (h.ne e).elim)
  · simp [h]
  exact iff_of_true (.inr (.inl h)) (fun e => (h.ne e.symm).elim)

theorem eval_ifTogether (v : V) (a b : F) (p : Clause F V) :
    (ifTogether v a b p).eval w ↔ (key w a v = key w b v → p.eval w) :=
  eval_ifEqual w _ _ p

theorem eval_ifSame (a b : Vector F V) (p : Clause F V) :
    (ifSame a b p).eval w ↔ (vec w a = vec w b → p.eval w) := by
  simp only [ifSame,eval_ifEqual,vec,Prod.mk.injEq,and_imp]

theorem eval_testIf (h : Prop) [Decidable h] (f : Unit → Clause F V) :
    (testIf h f).eval w ↔ (h → (f ()).eval w) := by
  unfold testIf
  split
  · simp_all
  · simp_all [Formula.eval]

end
end VertexDecision.PolicyPrint
