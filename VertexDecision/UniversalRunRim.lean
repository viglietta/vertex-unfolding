import VertexDecision.UniversalRunTree
import VertexDecision.ConnectorConvex

noncomputable section
namespace VertexDecision.Universal.Stock
open Flare Tilt Ten Cap Lock.Plate
open VertexMachine.UniversalRun (receiver)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

variable {n : ℕ} [NeZero n] {f : Fin n → V2}

def reverseList (g : Fin n → V2) := ((List.finRange n).map g).reverse

omit [NeZero n] in
private theorem occurrence (g : Fin n → V2) (i : Fin n) :
    g i ∈ Lock.Plate.corners (reverseList g) := by
  apply List.mem_reverse.mpr
  exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

private theorem wide (h : Shape.Clockwise f) (j : Fin n) (a : 0 ≠ j) (b : 0+1 ≠ j) :
    Three (Lock.Plate.corners (reverseList f)) := by
  have e := h 0 j a b
  have u : f 0 ≠ f (0+1) := by
    intro r
    rw [← r,sub_self] at e
    simp [Plane.det] at e
  have v : f 0 ≠ f j := by
    intro r
    rw [← r,sub_self] at e
    simp [Plane.det] at e
  have z : f (0+1) ≠ f j := by
    intro r
    rw [← r] at e
    simp [Plane.det,mul_comm] at e
  intro x y
  by_contra! d
  have k (i : Fin n) : f i = x ∨ f i = y :=
    or_iff_not_imp_left.mpr (d (f i) (occurrence f i))
  have := k 0
  have := k (0+1)
  have := k j
  grind

private theorem side (h : Shape.Clockwise f) (i : Fin n) :
    StrictSide (Lock.Plate.corners (reverseList f)) (f (i+1)) (f i) := by
  intro z hz
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
  by_cases a : i = j
  · exact .inr (.inl (congrArg f a.symm))
  by_cases b : i+1 = j
  · exact .inl (congrArg f b.symm)
  have r := h i j a b
  right
  right
  simp only [Plane.det,Lock.det,Prod.fst_sub,Prod.snd_sub] at r ⊢
  linarith only [r]

private theorem ring5 {g : Fin 5 → V2} (h : Shape.Clockwise g) :
    Perimeter (reverseList g) :=
  ⟨wide h 2 (by decide) (by decide),g 4,rfl,
   side h 3,side h 2,side h 1,side h 0,side h 4,trivial⟩

private theorem ring8 {g : Fin 8 → V2} (h : Shape.Clockwise g) :
    Perimeter (reverseList g) :=
  ⟨wide h 2 (by decide) (by decide),g 7,rfl,
   side h 6,side h 5,side h 4,side h 3,side h 2,side h 1,side h 0,side h 7,trivial⟩

private theorem ring9 {g : Fin 9 → V2} (h : Shape.Clockwise g) :
    Perimeter (reverseList g) :=
  ⟨wide h 2 (by decide) (by decide),g 8,rfl,
   side h 7,side h 6,side h 5,side h 4,side h 3,side h 2,side h 1,side h 0,side h 8,trivial⟩

private theorem ring10 {g : Fin 10 → V2} (h : Shape.Clockwise g) :
    Perimeter (reverseList g) :=
  ⟨wide h 2 (by decide) (by decide),g 9,rfl,
   side h 8,side h 7,side h 6,side h 5,side h 4,side h 3,side h 2,side h 1,side h 0,side h 9,trivial⟩

variable {L : ℚ}
def upper (L : ℝ) : Fin 5 → V2
  | 0 => (0,2*L)
  | 1 => (9/4*L,99/80)
  | 2 => (0,0)
  | 3 => (-3/2*L,33/40)
  | _ => (-9/4*L,117/80)

theorem upper_clockwise {L : ℝ} (big : 40000 ≤ L) : Shape.Clockwise (upper L) := by
  have b : 0 < L := by linarith
  have q := mul_le_mul_of_nonneg_right big b.le
  intro i j a c
  fin_cases i <;> fin_cases j
  all_goals try exact (a (by decide)).elim
  all_goals try exact (c (by decide)).elim
  all_goals norm_num [upper,Plane.det]
  all_goals linarith only [b,q]

def rim (L : ℚ) (m : ℕ) (p : Piece m) :=
  match p with
  | .inl true => (receiver L).map real2
  | .inl false => ((vertices L m p).map real2).reverse
  | .inr _ => ((vertices L m p).map real2).reverse

theorem rich (big : (40000:ℚ) ≤ L) (m : ℕ) (p : Piece m) : Perimeter (rim L m p) := by
  have big' : (40000:ℝ) ≤ L := by exact_mod_cast big
  rcases p with (_|_)|⟨j,i⟩
  · rw [rim,vertices,List.map_map]
    have e : real2 ∘ base L = Connector.plate L (Connector.long L) (Connector.short L) :=
      funext (base_real L)
    rw [e]
    exact ring10 (Connector.design big').1.all_sides
  · have e : rim L m (.inl true) = reverseList (upper L) := by
      change (receiver L).map real2 =
        [upper L 4,upper L 3,upper L 2,upper L 1,upper L 0]
      simp [receiver,upper,real2]
    rw [e]
    exact ring5 (upper_clockwise big')
  have r := (pattern big m j).1
  rw [rim,vertices,polygon,ite_eq_right (ne_of_lt i.isLt)]
  split
  · rw [List.map_map]
    have e : real2 ∘ shifted Shape.Vdata (slope L j) = Shape.V (World.key L j) :=
      funext (shifted_real _ L j)
    rw [e]
    exact ring8 (Shape.V_clockwise r.pos r.cap)
  split
  · rw [List.map_map]
    have e : real2 ∘ shifted Shape.Udata (slope L j) = Shape.U (World.key L j) :=
      funext (shifted_real _ L j)
    rw [e]
    exact ring9 (Shape.U_clockwise r.pos r.cap)
  rw [List.map_map]
  have e : real2 ∘ lead = Narrow.vertex (1/50) := funext lead_real
  rw [e]
  exact ring8 (Narrow.clockwise (by norm_num) le_rfl)

end VertexDecision.Universal.Stock
