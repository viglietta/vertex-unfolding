import VertexDecision.Trunks

namespace VertexDecision.Trace

inductive Pole
  | top | bottom | left | right
  deriving DecidableEq, Repr

namespace Pole

def endPt : Pole → Pt
  | .top => (0,12)
  | .bottom => (0,-12)
  | .left => (-12,0)
  | .right => (12,0)

def elbow : Pole → ℤ
  | .top => 0
  | .right => 24
  | .left | .bottom => -24

def height : Pole → ℤ
  | .top => 12
  | .bottom => -24
  | .left | .right => 0

def lead (r : Pole) (p : Pt) :=
  let x := p.1
  let y := p.2
  let a := r.elbow
  let b := r.height
  let q := r.endPt
  (x=0 ∧ 40 ≤ y ∧ y ≤ 60) ∨
  (min 0 a ≤ x ∧ x ≤ max 0 a ∧ y=40) ∨
  (x=a ∧ b ≤ y ∧ y ≤ 40) ∨
  (min a q.1 ≤ x ∧ x ≤ max a q.1 ∧ y=b) ∨
  (x=q.1 ∧ b ≤ y ∧ y ≤ q.2)

variable {p q : Pt} {r : Pole}

theorem geometry (h : r.lead p) :
    |p.1| ≤ 24 ∧ -24 ≤ p.2 ∧ p.2 ≤ 60 ∧
    (|p.1| ≥ 12 ∨ |p.2| ≥ 12) ∧ (40 < p.2 → p.1 = 0) := by
  cases r <;> simp only [lead,elbow,height,endPt,abs_eq_max_neg] at h ⊢ <;> omega

theorem enters (h : r.lead p) (a : |p.1| < 24) (b : |p.2| < 24) :
    (r = .top ∧ p.1 = 0 ∧ 12 ≤ p.2) ∨
    (r = .bottom ∧ p.1 = 0 ∧ p.2 ≤ -12) ∨
    (r = .left ∧ p.1 ≤ -12 ∧ p.2 = 0) ∨
    (r = .right ∧ 12 ≤ p.1 ∧ p.2 = 0) := by
  rw [abs_lt] at a b
  cases r <;> simp [lead,elbow,height,endPt] at h ⊢ <;> omega

theorem apart (a : r.lead p) (b : r.lead q) : ¬ near 12 p (-q) := by
  cases r <;> simp only [lead,elbow,height,endPt,near,Prod.fst_neg,Prod.snd_neg,abs_lt] at a b ⊢
    <;> omega

theorem end_mem (r : Pole) : r.lead r.endPt := by
  cases r <;> simp [lead,elbow,height,endPt]

theorem path (r : Pole) : connected {p | r.lead p} (0,60) := by
  let S : Set Pt := {p | r.lead p}
  let a := r.elbow
  let b := r.height
  let q := r.endPt
  have e : b ≤ 40 := by cases r <;> decide
  have segment (y : ℤ) (l : 40 ≤ y) (h : y ≤ 60) : walk S (0,60) (0,y) := by
    apply col
    intro t g k
    exact .inl ⟨rfl,by omega,by omega⟩
  have turn (x : ℤ) (l : min 0 a ≤ x) (h : x ≤ max 0 a) : walk S (0,60) (x,40) := by
    refine (segment _ le_rfl (by decide)).trans (row S ?_)
    intro t g k
    exact .inr (.inl ⟨by change min 0 a ≤ t; omega,by change t ≤ max 0 a; omega,rfl⟩)
  have descend (y : ℤ) (l : b ≤ y) (h : y ≤ 40) : walk S (0,60) (a,y) := by
    refine (turn _ (min_le_right _ _) (le_max_right _ _)).trans (col S ?_)
    intro t g k
    exact .inr (.inr (.inl ⟨rfl,by change b ≤ t; omega,by omega⟩))
  have crossbar (x : ℤ) (l : min a q.1 ≤ x) (h : x ≤ max a q.1) : walk S (0,60) (x,b) := by
    refine (descend _ le_rfl e).trans (row S ?_)
    intro t g k
    exact .inr (.inr (.inr (.inl ⟨by change min a q.1 ≤ t; omega,
      by change t ≤ max a q.1; omega,rfl⟩)))
  refine ⟨.inl ⟨rfl,by decide,le_rfl⟩,?_⟩
  rintro ⟨x,y⟩ h
  change r.lead (x,y) at h
  simp only [lead] at h
  rcases h with ⟨rfl,l,g⟩|⟨l,g,rfl⟩|⟨rfl,l,g⟩|⟨l,g,rfl⟩|⟨rfl,l,g⟩
  · exact segment y l g
  · exact turn x l g
  · exact descend y l g
  · exact crossbar x l g
  · refine (crossbar _ (min_le_right _ _) (le_max_right _ _)).trans (col S ?_)
    intro t h k
    change b ≤ y at l
    change y ≤ q.2 at g
    exact .inr (.inr (.inr (.inr ⟨rfl,by change b ≤ t; omega,by change t ≤ q.2; omega⟩)))

end Pole
end VertexDecision.Trace
