import VertexDecision.UniversalFabricSeats

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

open Tilt

variable {p q : Pt} {e : step p q} {flip entry : Bool} {L : ℚ}

def nominal (flip entry : Bool) (L : ℚ) (i : Fin 10) : P2 :=
  let z := Stock.base L i
  let a : ℚ := 1/(10*L)
  let y := if flip then -z.1 else z.1
  if entry then (a*z.2,-a*y) else (-a*z.2,a*y)

def turn (flip entry : Bool) : Pose :=
  ⟨0,(0,if entry = flip then 1 else -1),(if entry then 1 else -1,0),
    by cases entry <;> cases flip <;> constructor <;> norm_num [sq2,dot2]⟩

def print (flip entry : Bool) (L : ℚ) := real2 ∘ nominal flip entry L

theorem print_real (flip entry : Bool) (L : ℚ) (i : Fin 10) :
    print flip entry L i = embed (turn flip entry) 0 (factor L) (peg L i) := by
  rw [print,Function.comp_apply,peg,← Stock.base_real]
  cases flip <;> cases entry <;> ext <;>
    simp [nominal,embed,turn,factor,Lock.place,real2]

theorem print_x (flip entry : Bool) (L : ℚ) (i : Fin 10) :
    (print flip entry L i).1 = (if entry then factor L else -factor L) * (peg L i).2 := by
  rw [print_real]
  cases entry <;> simp [embed,turn,Lock.place]

theorem print_metric (e : step p q) (flip entry : Bool) (L : ℚ) (i j : Fin 10) :
    sq2 (print flip entry L i - print flip entry L j) =
      sq2 (shape e flip L i - shape e flip L j) := by
  rw [print_real,print_real,scaled]
  exact (scaled (view e flip false) (center p q (offset p q) false) (factor L)
    (peg L i) (peg L j)).symm

theorem print_turn (e : step p q) (flip entry : Bool) (L : ℚ) (i j k : Fin 10) :
    Cell.turn (print flip entry L i) (print flip entry L j) (print flip entry L k) =
      Cell.turn (shape e flip L i) (shape e flip L j) (shape e flip L k) := by
  have u : Lock.det (turn flip entry).u (turn flip entry).v =
      Lock.det (view e flip false).u (view e flip false).v := by
    have h := direction e flip
    cases flip <;> cases entry <;>
      simp [turn,view,Lock.det,hand] at h ⊢ <;> linarith only [h]
  rw [print_real,print_real,print_real]
  change Lock.det _ _ = Lock.det _ _
  rw [area,u]
  exact (area (view e flip false) (center p q (offset p q) false) (factor L)
    (peg L j) (peg L k) (peg L i)).symm

def clearance (L : ℝ) := factor L * (5/2*L-1)

theorem broad (flip entry : Bool) (big : (40000:ℚ) ≤ L) :
    0 < clearance L ∧ ExceedsWidth (Set.range (print flip entry L)) (clearance L) := by
  have b : (40000:ℝ) ≤ L := by exact_mod_cast big
  have pos := factor_pos b
  have h := (design b).1.width (S:=Set.range (peg L)) (fun i => ⟨i,rfl⟩)
  have g : Set.range (print flip entry L) =
      embed (turn flip entry) 0 (factor L) '' Set.range (peg L) := by
    rw [← Set.range_comp,show print flip entry L =
      embed (turn flip entry) 0 (factor L) ∘ peg L from funext (print_real _ _ _)]
  rw [g]
  exact ⟨mul_pos pos (by linarith),width pos _ _ h⟩

theorem leftmost (flip entry : Bool) (big : (40000:ℚ) ≤ L) (i : Fin 10)
    (h : i ≠ seat (entry,none)) :
    (print flip entry L (seat (entry,none))).1 < (print flip entry L i).1 := by
  have b : (40000:ℝ) ≤ L := by exact_mod_cast big
  rw [print_x,print_x]
  cases entry
  · exact mul_lt_mul_of_neg_left ((Connector.vertical b).2.2 i h) (neg_neg_of_pos (factor_pos b))
  exact mul_lt_mul_of_pos_left ((Connector.vertical b).2.1 i h) (factor_pos b)

theorem x_injective (flip entry : Bool) (big : (40000:ℚ) ≤ L) :
    Function.Injective (fun i => (print flip entry L i).1) := by
  have b : (40000:ℝ) ≤ L := by exact_mod_cast big
  have h : (if entry then factor L else -factor L) ≠ 0 := by
    split
    · exact (factor_pos b).ne'
    exact neg_ne_zero.mpr (factor_pos b).ne'
  intro i j e
  simp only [print_x] at e
  exact (Connector.vertical b).1 (mul_left_cancel₀ h e)

theorem projection_bound (flip entry : Bool) (big : (40000:ℚ) ≤ L) (i : Fin 10) :
    |(print flip entry L i).1 - (print flip entry L (i+1)).1| < factor L * limit L i := by
  have b : (40000:ℝ) ≤ L := by exact_mod_cast big
  have pos := factor_pos b
  have h : |if entry then factor L else -factor L| = factor L := by
    split <;> simp [abs_of_pos pos]
  rw [print_x,print_x,← mul_sub,abs_mul,h]
  exact mul_lt_mul_of_pos_left ((design b).1.spans i) pos

theorem span (flip entry : Bool) (big : (40000:ℚ) ≤ L) (i : Fin 10) :
    |(print flip entry L i).1 - (print flip entry L (i+1)).1| < clearance L := by
  have b : (40000:ℝ) ≤ L := by exact_mod_cast big
  apply lt_of_lt_of_le (projection_bound flip entry big i)
  apply mul_le_mul_of_nonneg_left _ (factor_pos b).le
  unfold limit
  split <;> linarith

theorem socket_span (flip entry : Bool) (big : (40000:ℚ) ≤ L) (i : Fin 10) (s : Seat)
    (h : i = seat s ∨ i+1 = seat s) :
    |(print flip entry L i).1 - (print flip entry L (i+1)).1| < factor L * 2 := by
  have r : ∀ (i : Fin 10) (s : Seat), (i = seat s ∨ i+1 = seat s) →
      ¬ (i = 4 ∨ i = 9) := by decide
  have w := projection_bound flip entry big i
  rwa [limit,ite_eq_right (r i s h)] at w

end VertexDecision.Universal.Fabric

