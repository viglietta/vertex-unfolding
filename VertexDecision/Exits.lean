import VertexDecision.Genealogy
import VertexDecision.LowFrame

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Plane
open scoped Classical

variable {U K R : Type} (A : Pins U K R) (C : R → V2)

def ConvexRows := ∀ x y, A.owner x = A.owner y → y ≠ x → y ≠ A.along x →
  0 < Cell.turn (C x) (C (A.along x)) (C y)

def DistinctX := ∀ x y, A.owner x = A.owner y → x ≠ y → (C x).1 ≠ (C y).1

variable {A} in
def Ancestry.Forward (P : A.Ancestry) (c : R → V2) :=
  ∀ (v : U), v ≠ P.root → ∀ x, A.owner x = v → x ≠ P.entry v →
    (c (P.entry v)).1 < (c x).1

theorem exposed_corner (h : A.ConvexRows C) (g : A.DistinctX C) (p : R) :
    ∃ n : V2, n.2 ≠ 0 ∧ ∀ x, A.owner x = A.owner p → x ≠ p →
      dot2 n (C x-C p) < 0 := by
  let l := A.along.symm p
  let r := A.along p
  have el : A.along l = p := A.along.apply_symm_apply _
  have al : A.owner l = A.owner p := by rw [← A.stays l,el]
  have lr : l ≠ r := fun e => A.long p ((congrArg A.along e.symm).trans el)
  have pr : p ≠ r := (A.plates.next_ne p).symm
  have dx := g p r (A.stays p).symm pr
  let normal (t : ℝ) : V2 :=
    ((C p).2-(C l).2 + t*((C r).2-(C p).2),
      (C l).1-(C p).1 + t*((C p).1-(C r).1))
  have pick : ∃ t, 0 < t ∧ (normal t).2 ≠ 0 := by
    by_cases a : (normal 1).2 = 0
    · refine ⟨2,by norm_num,fun b => dx ?_⟩
      dsimp [normal] at a b
      linarith
    · exact ⟨1,by norm_num,a⟩
  obtain ⟨t,b,e⟩ := pick
  refine ⟨normal t,e,?_⟩
  intro x own xp
  have eq : dot2 (normal t) (C x-C p) =
      -(Cell.turn (C l) (C p) (C x)) - t*Cell.turn (C p) (C r) (C x) := by
    simp [dot2,normal,Cell.turn,Plane.det]
    ring
  rw [eq]
  have hl (z : x ≠ l) : 0 < Cell.turn (C l) (C p) (C x) := by
    simpa only [el] using h l x (al.trans own.symm) z (by rw [el]; exact xp)
  have hr (z : x ≠ r) : 0 < Cell.turn (C p) (C r) (C x) :=
    h p x own.symm xp z
  by_cases m : x = l
  · have w := mul_pos b (hr (m ▸ lr))
    rw [m] at w ⊢
    have z : Cell.turn (C l) (C p) (C l) = 0 := by simp [Cell.turn,Plane.det]
    linarith
  by_cases k : x = r
  · have u := hl m
    rw [k] at u ⊢
    have z : Cell.turn (C p) (C r) (C r) = 0 := by simp [Cell.turn,Plane.det,mul_comm]
    rw [z,mul_zero,sub_zero]
    exact neg_neg_of_pos u
  linarith [hl m,mul_pos b (hr k)]

def slope (v : V2) := v.2/v.1

structure Supports (N : R → V2) (B : ℚ) : Prop where
  pos : 1 < B
  heights : ∀ x, (N x).2 ≠ 0
  steep : ∀ x, |-(N x).1/(N x).2| < (B:ℝ)
  chords : ∀ x y, |slope (C x-C y)| < (B:ℝ)
  top : ∀ p x, A.owner x = A.owner p → x ≠ p → dot2 (N p) (C x-C p) < 0

theorem supports [Fintype R] (h : A.ConvexRows C) (g : A.DistinctX C) :
    ∃ N B, A.Supports C N B := by
  choose N e f using A.exposed_corner C h g
  let b (p : R × R) := max |-(N p.1).1/(N p.1).2| |slope (C p.1-C p.2)|
  obtain ⟨v,hv⟩ := Set.finite_range b |>.bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 v)
  have t (x y : R) : b (x,y) < ((n:ℚ):ℝ) := by
    push_cast
    exact (hv (Set.mem_range_self (x,y))).trans_lt ((le_max_right _ _).trans_lt hn)
  refine ⟨N,n,⟨?_,e,fun x => (max_lt_iff.mp (t x x)).1,
    fun x y => (max_lt_iff.mp (t x y)).2,f⟩⟩
  exact_mod_cast ((le_max_left _ _).trans_lt hn)

end VertexDecision.Cap.Pins
