import VertexDecision.UniversalJawCertified
import VertexDecision.UniversalSocketBlock

noncomputable section
namespace VertexDecision.Universal.Jaw
open Flare Ten.End Bar Bar.Node

def vertices (d δ : ℝ) (up left : Bool) : Set V2 :=
  toBoard left '' (if up then Set.range (upper d δ left) else Set.range (outline d δ left))

def cheek (left : Bool) := localPoint (hand left (10000000,-20000000))
def rear (left : Bool) := localPoint (joint (arm left 17))
def high (left : Bool) := localPoint (hand left (10000000,5000000))
def small (left : Bool) := localPoint (hand left (1,10000000))
def tall (left : Bool) : V2 := (if left then -1/10000000000 else 1/10000000000,rise)

theorem lower_data (d δ : ℝ) (left : Bool) :
    let p := fun i => toBoard left (outline d δ left i)
    p 2 = rear left ∧ p (tip left) = 0 ∧
      p (if left then 5 else 8) = cheek left ∧
      p (if left then 8 else 5) = tall left := by
  cases left <;>
    norm_num [outline,lower,tip,tall,lip,shape,expand,jawR,jawL,front,lowerR,lowerL,
      frac,at_zero,toBoard,cheek,rear,localPoint,joint,line,hand,Prod.ext_iff]

theorem upper_data (d δ : ℝ) (left : Bool) :
    let p := fun i => toBoard left (upper d δ left i)
    p 2 = rear left ∧ p 6 = 0 ∧
      p (if left then 5 else 7) = cheek left ∧
      p (if left then 7 else 5) = high left := by
  cases left <;>
    norm_num [upper,upperR,upperL,shape,expand,jawR,jawL,front,pointed,
      frac,at_zero,toBoard,cheek,rear,high,localPoint,joint,line,hand,Prod.ext_iff]

theorem pins (d δ : ℝ) (up left : Bool) :
    rear left ∈ vertices d δ up left ∧ (0:V2) ∈ vertices d δ up left ∧
    cheek left ∈ vertices d δ up left ∧
    (if up then high left else tall left) ∈ vertices d δ up left := by
  cases up
  · obtain ⟨a,b,c,e⟩ := lower_data d δ left
    exact ⟨⟨_,⟨_,rfl⟩,a⟩,⟨_,⟨_,rfl⟩,b⟩,⟨_,⟨_,rfl⟩,c⟩,⟨_,⟨_,rfl⟩,e⟩⟩
  obtain ⟨a,b,c,e⟩ := upper_data d δ left
  exact ⟨⟨_,⟨_,rfl⟩,a⟩,⟨_,⟨_,rfl⟩,b⟩,⟨_,⟨_,rfl⟩,c⟩,⟨_,⟨_,rfl⟩,e⟩⟩

def φ : ℝ := 1000000/1000001
def ψ : ℝ := (1/10000000-φ/10000000000)*(8/23)

theorem blend (left : Bool) :
    0 < φ ∧ 0 < ψ ∧ φ+ψ < 1 ∧ small left = φ • tall left + ψ • rear left := by
  cases left <;> norm_num [small,tall,rear,φ,ψ,localPoint,joint,line,hand,rise,Prod.ext_iff]

theorem shoulder (d δ : ℝ) (left : Bool) :
    small left ∈ convexHull ℝ (vertices d δ false left) := by
  obtain ⟨m,o,_,k⟩ := pins d δ false left
  obtain ⟨a,b,c,e⟩ := blend left
  rw [e]
  have t := Lock.Plate.hull_three (x:=tall left) (y:=rear left) o
    (by rw [zero_add]; exact k) (by rw [zero_add]; exact m) a.le b.le c.le
  rwa [zero_add] at t

theorem retained (d δ : ℝ) (up left : Bool) {p : XY}
    (h : p ∈ SocketBlock.corners up (arm left 17)) :
    localPoint p ∈ convexHull ℝ (vertices d δ up left) := by
  obtain ⟨m,o,c,k⟩ := pins d δ up left
  have e : p = joint (arm left 17) ∨ p = (0,0) ∨ p = hand left (10000000,-20000000) ∨
      p = if up then hand left (10000000,5000000) else hand left (1,10000000) := by
    cases up <;> cases left <;>
      norm_num [SocketBlock.corners,SocketBlock.controls,keep,core,upperFront,
        joint,line,hand] at h ⊢ <;> exact h
  rcases e with rfl|rfl|rfl|rfl
  · exact subset_convexHull ℝ _ m
  · have z : localPoint (0,0) = 0 := by apply Prod.ext <;> simp [localPoint]
    rw [z]; exact subset_convexHull ℝ _ o
  · exact subset_convexHull ℝ _ c
  cases up
  · exact shoulder d δ left
  exact subset_convexHull ℝ _ k

end VertexDecision.Universal.Jaw
