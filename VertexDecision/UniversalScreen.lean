import VertexDecision.TenLift
import VertexDecision.RigidMotion
import VertexDecision.PlaneTest

noncomputable section
namespace VertexDecision.Universal
open Flare Trace.Build

abbrev XY := ℤ × ℤ

def realPt (p : XY) : V2 := (p.1,p.2)

def placed (a : Motion) (ps : List XY) : Set V2 :=
  {v | ∃ p ∈ ps, a.go (realPt p) = v}

def screen (n : V2) (A B : Set V2) : Prop :=
  sq2 n = 1 ∧ ((∀ a ∈ A, ∀ b ∈ A, dot2 n a = dot2 n b) ∨
    (∀ a ∈ B, ∀ b ∈ B, dot2 n a = dot2 n b) ∨
    (∀ a ∈ A, ∀ b ∈ B, dot2 n a ≤ dot2 n b))

theorem unit_component {n : V2} (h : sq2 n = 1) : |n.1| ≤ 1 ∧ |n.2| ≤ 1 := by
  simp only [sq2,dot2] at h
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg n.1, sq_nonneg n.2]

theorem normalize (n : V2) (h : n ≠ 0) :
    ∃ w : V2, sq2 w = 1 ∧ ∃ k : ℝ, 0 < k ∧ ∀ p, dot2 n p = k * dot2 w p := by
  have pos : 0 < sq2 n := by
    simp only [sq2,dot2]
    by_cases u : n.1 = 0
    · have v : n.2 ≠ 0 := fun z => h (Prod.ext u z)
      rw [u,zero_mul,zero_add]
      exact mul_self_pos.mpr v
    exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr u) (mul_self_nonneg _)
  let k := Real.sqrt (sq2 n)
  have kp : 0 < k := Real.sqrt_pos.mpr pos
  have kk : k ^ 2 = sq2 n := Real.sq_sqrt pos.le
  refine ⟨(n.1/k,n.2/k),?_,k,kp,?_⟩
  · simp only [sq2,dot2] at kk ⊢
    field_simp
    nlinarith
  · intro p
    simp only [dot2]
    field_simp

theorem screen_of_apart {A B : Set V2} (h : Apart A B) : ∃ n, screen n A B := by
  rcases h with ⟨n,t,p,w⟩|⟨n,t,p,w⟩|⟨n,t,p,w,u⟩
  · obtain ⟨v,a,k,g,e⟩ := normalize n p
    refine ⟨v,a,.inl ?_⟩
    intro x hx y hy
    apply mul_left_cancel₀ g.ne'
    rw [← e, ← e, w x hx, w y hy]
  · obtain ⟨v,a,k,g,e⟩ := normalize n p
    refine ⟨v,a,.inr (.inl ?_)⟩
    intro x hx y hy
    apply mul_left_cancel₀ g.ne'
    rw [← e, ← e, w x hx, w y hy]
  · obtain ⟨v,a,k,g,e⟩ := normalize n p
    refine ⟨v,a,.inr (.inr ?_)⟩
    intro x hx y hy
    apply le_of_mul_le_mul_left _ g
    rw [← e, ← e]
    exact (w x hx).trans (u y hy)

theorem flat_const {A : Set V2} {n : V2} (p : n ≠ 0)
    (h : ∀ x ∈ A, ∀ y ∈ A, dot2 n x = dot2 n y) : Flat A := by
  rcases A.eq_empty_or_nonempty with rfl|⟨y,w⟩
  · exact ⟨n,0,p,by simp⟩
  exact ⟨n,dot2 n y,p,fun x hx => h x hx y w⟩

theorem screen_iff (A B : Set V2) :
    Disjoint (interior (convexHull ℝ A)) (interior (convexHull ℝ B)) ↔
      ∃ n, screen n A B := by
  rw [separation_iff]
  refine ⟨screen_of_apart,?_⟩
  rintro ⟨n,u,h⟩
  have nz : n ≠ 0 := by rintro rfl; norm_num [sq2,dot2] at u
  rcases h with a|b|c
  · exact .inl (flat_const nz a)
  · exact .inr (.inl (flat_const nz b))
  rcases A.eq_empty_or_nonempty with rfl|⟨x,s⟩
  · exact .inl (flat_const nz (by simp))
  rcases B.eq_empty_or_nonempty with rfl|⟨y,t⟩
  · exact .inr (.inl (flat_const nz (by simp)))
  have ne : (dot2 n '' A).Nonempty := ⟨_,x,s,rfl⟩
  have bd : BddAbove (dot2 n '' A) := by
    refine ⟨dot2 n y,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    exact c a ha y t
  refine .inr (.inr ⟨n,sSup (dot2 n '' A),nz,fun a ha => le_csSup bd ⟨a,ha,rfl⟩,?_⟩)
  intro b hb
  apply csSup_le ne
  rintro _ ⟨a,ha,rfl⟩
  exact c a ha b hb

structure Pin (F : Type) where
  src : F
  dst : F
  left : XY
  right : XY

structure Board (F : Type) where
  corners : F → List XY
  pins : List (Pin F)
  welds : List (F × F)

variable {F : Type}

def Board.layout (D : Board F) (M : F → Motion) : Prop :=
  (∀ p ∈ D.pins, (M p.src).go (realPt p.left) = (M p.dst).go (realPt p.right)) ∧
  ∀ i j, i ≠ j →
    Disjoint (interior (convexHull ℝ (placed (M i) (D.corners i))))
      (interior (convexHull ℝ (placed (M j) (D.corners j))))

def Board.rigid (D : Board F) (M : F → Motion) : Prop :=
  D.layout M ∧ ∀ w ∈ D.welds, (M w.1).u = (M w.2).u ∧ (M w.1).v = (M w.2).v

end VertexDecision.Universal
