import VertexDecision.Walk
import VertexDecision.Plates

namespace VertexDecision.Trace
open Lock.Plate

def mask (x y : ℤ) :=
  (x%4 ≠ 0 ∨ y%4 ≠ 0) ∧ (x%4 = 2 → y%4 = 0) ∧ (y%4 = 2 → x%4 = 0)

def even (p : Pt) := (p.1+p.2)%2 = 0

instance (p : Pt) : Decidable (even p) := by unfold even; infer_instance

theorem step_split {p q : Pt} (h : step p q) :
    (q.1=p.1+1 ∧ q.2=p.2) ∨ (q.1=p.1-1 ∧ q.2=p.2) ∨
    (q.1=p.1 ∧ q.2=p.2+1) ∨ (q.1=p.1 ∧ q.2=p.2-1) := by
  simp only [step,abs_eq_max_neg] at h
  omega

theorem opposite {p q : Pt} (h : step p q) : even p ↔ ¬ even q := by
  have := step_split h
  unfold even
  omega

theorem no_four {x y : ℤ} (e : mask x y) (a : mask (x+1) y) (b : mask (x-1) y)
    (c : mask x (y+1)) (d : mask x (y-1)) : False := by
  unfold mask at *
  omega

theorem no_three_x {x y : ℤ} (e : mask x y) (par : (x+y)%2 = 0)
    (a : mask (x+1) y) (b : mask (x-1) y) :
    ¬ mask x (y+1) ∧ ¬ mask x (y-1) := by
  unfold mask at *
  omega

theorem no_three_y {x y : ℤ} (e : mask x y) (par : (x+y)%2 = 0)
    (a : mask x (y+1)) (b : mask x (y-1)) :
    ¬ mask (x+1) y ∧ ¬ mask (x-1) y := by
  unfold mask at *
  omega

def marking (owner active : Bool) : Label :=
  if active then (if owner then .double else .single) else .plain

theorem labels {p : Pt} (e : mask p.1 p.2) (a b c d : Bool)
    (h : a → mask (p.1+1) p.2) (i : b → mask (p.1-1) p.2)
    (j : c → mask p.1 (p.2+1)) (k : d → mask p.1 (p.2-1)) :
    let tag := decide (even p)
    Allowed (marking tag d) (marking tag a) (marking tag c) (marking tag b) := by
  by_cases r : even p
  · have u : a → b → ¬c ∧ ¬d := by
      intro v w
      have z := no_three_x e r (h v) (i w)
      exact ⟨fun t => z.1 (j t),fun t => z.2 (k t)⟩
    have l : c → d → ¬a ∧ ¬b := by
      intro v w
      have z := no_three_y e r (j v) (k w)
      exact ⟨fun t => z.1 (h t),fun t => z.2 (i t)⟩
    simp only [r,decide_true]
    cases a <;> cases b <;> cases c <;> cases d <;> first | (unfold Allowed; decide) | simp_all
  · have u : a → b → c → d → False := fun x y z w => no_four e (h x) (i y) (j z) (k w)
    simp only [r,decide_false]
    cases a <;> cases b <;> cases c <;> cases d <;> first | (unfold Allowed; decide) | simp_all

def anchor (p : Pt) : Pt := (4*p.1,4*p.2)
def offset (x y : ℤ) :=
  (|x|≤1 ∧ |y|≤1 ∧ (x ≠ 0 ∨ y ≠ 0)) ∨
  (|x| = 2 ∧ y=0) ∨ (x=0 ∧ |y|=2)

def stamp (p : Pt) : Set Pt :=
  {q | offset (q.1-4*p.1) (q.2-4*p.2)}

def expand (S : Set Pt) : Set Pt := {q | ∃ p ∈ S, q ∈ stamp p}

theorem stamp_mask {q p : Pt} (h : q ∈ stamp p) : mask q.1 q.2 := by
  change offset _ _ at h
  simp only [offset,abs_eq_max_neg] at h
  unfold mask
  omega

theorem bound_stamp {q p : Pt} (h : q ∈ stamp p) :
    |q.1-4*p.1| ≤ 2 ∧ |q.2-4*p.2| ≤ 2 := by
  change offset _ _ at h
  simp only [offset,abs_eq_max_neg] at h ⊢
  omega

theorem margin {S T : Set Pt} {u : ℤ} (far : ∀ p ∈ S, ∀ q ∈ T, ¬ near u p q)
    {a b : Pt} (f : a ∈ expand S) (g : b ∈ expand T) : ¬ near (4*u-4) a b := by
  obtain ⟨p,hp,f⟩ := f
  obtain ⟨q,hq,g⟩ := g
  have n := far p hp q hq
  have r := bound_stamp f
  have t := bound_stamp g
  simp only [near,abs_lt,abs_le] at n r t ⊢
  omega

end VertexDecision.Trace
