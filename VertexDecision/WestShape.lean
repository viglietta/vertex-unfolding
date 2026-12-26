import VertexDecision.West

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Near)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot} {i j : ℕ}
    {a : Fin 8} {t : Test} {b : Bool}


variable {u v p q : Main Q} {w r f g : Pole} {c d : Bool}

theorem safer {x y : V2} {t : ℝ} (tiny : Tiny s) (a : Far x) (b : Far y)
    (l : 0 ≤ t) (m : t ≤ 1) :
    s ≤ (bend s x y t).2 := by
  have r : |y.1-x.1| ≤ 12 := by
    rw [abs_le]; constructor <;> linarith [(abs_le.mp a.1.1).1,(abs_le.mp a.1.1).2,
      (abs_le.mp b.1.1).1,(abs_le.mp b.1.1).2]
  have v : (Lock.delta s)^2 ≤ 1/10^16 := (rounding tiny.1 tiny.sm).2.1
  have k : (Lock.delta s)^2*(y.1-x.1) ≤ 1/100 := by
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp r).2 (sq_nonneg (Lock.delta s))]
  have d := mul_le_mul_of_nonneg_right k (mul_nonneg l (sub_nonneg.mpr m))
  have e : (bend s x y t).2 = (1-t)*x.2+t*y.2-((Lock.delta s)^2*(y.1-x.1))*(t*(1-t)) := by
    simp [bend,Lock.delta,perp]; ring
  rw [e]
  linarith [mul_le_mul_of_nonneg_left a.2 (sub_nonneg.mpr m),mul_le_mul_of_nonneg_left b.2 l,
    sq_nonneg t,tiny.sm]

theorem mid_west {a b : Label} (tiny : Tiny s) {z : V2} (h : z ∈ piece s a b) :
    s ≤ (turn z).2 ∧ s ≤ (turn (turn z)).2 := by
  have pos := tiny.1
  have sm := tiny.sm
  simp only [piece,List.mem_append,or_assoc] at h
  rcases h with h|h
  · obtain ⟨x,y,_⟩ := far_corners (rear_support pos sm _ h).1
    exact ⟨sm.trans (le_trans (by norm_num) x.2),sm.trans (le_trans (by norm_num) y.2)⟩
  obtain ⟨t,lo,hi,rfl⟩ := caps pos sm _ _ _ h
  obtain ⟨x,y,_⟩ := far_corners (rear_support pos sm _ (finish s a)).1
  obtain ⟨_,u,v⟩ := far_corners (rear_support pos sm _ (Lock.Plate.start s b)).1
  simp only [turn_bend]
  exact ⟨safer tiny x u lo hi,safer tiny y v lo hi⟩

theorem west_shape (tiny : Tiny s) {x : V2} {b : Label}
    (pt : x ∈ Lock.Plate.corners (ordinary s .plain b .plain .plain)) :
    (westPoint s).1 ≤ x.1 := by
  have y : turn x ∈ Lock.Plate.corners (ordinary s .plain .plain b .plain) := by
    rw [←spin s .plain .plain b .plain]
    exact ⟨_,pt,rfl⟩
  suffices s ≤ (turn x).2 by
    simp [westPoint,quarter,turn,short] at this ⊢
    linarith
  generalize turn x = z at *
  simp only [Lock.Plate.corners,Set.mem_ofPred_eq,ordinary,List.mem_append,List.mem_map] at y
  rcases y with ((h|⟨j,h,rfl⟩)|⟨j,h,rfl⟩)|⟨j,h,rfl⟩
  · simp [piece,rear,after,before,Label.bond,Label.owns] at h
    rcases h with rfl|rfl <;> simp [untagged,short] <;> linarith [tiny.1]
  · exact (mid_west tiny h).1
  · exact (mid_west tiny h).2
  · simp [piece,rear,after,before,Label.bond,Label.owns] at h
    rcases h with rfl|rfl <;> simp [turn,untagged,short] <;> linarith [tiny.sm,tiny.1]

namespace Design
variable (D : Design Q s)

def lowerX := (D.pos (.main 0 0)).1 - 15364

theorem col_min {o : Node} (use : o.used (n+3*m)) :
    (D.pos (.main 0 0)).1 - o.col ≤ (D.pos o).1 := by
  have t := telescope (small_steps D.scale D.board).x (Node.limits use).1 (Nat.zero_le _)
  change |dx D.F o.col - dx D.F 0| ≤ _ at t
  rw [D.shift_x use,D.pos_main]
  simp only [dx,F,shifts_bodies,Nat.cast_zero,sub_zero,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) o.col)] at t
  linarith [(abs_le.mp t).1]

theorem spot_bound (u : Main Q) : D.lowerX ≤ (D.spot u).1 ∧
    ((pointOf Q u).1 ≠ -7682 → D.lowerX+2 ≤ (D.spot u).1) := by
  have b := leftmost u
  have x : (20480:ℝ)*(home Q u).col-12802 ≤ (pointOf Q u).1 := by exact_mod_cast b.2.1
  have y : (-7682:ℝ) ≤ (pointOf Q u).1 := by exact_mod_cast b.1
  have q := D.col_min (home_used u)
  change _ ≤ 2*((pointOf Q u).1:ℝ)+(D.pos (home Q u)).1 ∧
    (_ → _ ≤ 2*((pointOf Q u).1:ℝ)+(D.pos (home Q u)).1)
  unfold lowerX
  by_cases l : (home Q u).col = 0
  · simp only [l,Nat.cast_zero] at q
    refine ⟨by linarith,fun i => ?_⟩
    have m : (-7681:ℝ) ≤ (pointOf Q u).1 := by exact_mod_cast (by omega : -7681 ≤ (pointOf Q u).1)
    linarith
  · have m : (1:ℝ) ≤ (home Q u).col := by exact_mod_cast (by omega : 1 ≤ (home Q u).col)
    exact ⟨by linarith,fun _ => by linarith⟩

theorem start_x :
    (D.draw (.inl (westTile _)) (westPoint s)).1 = D.lowerX - 1 + 2*s/5 := by
  rw [D.aligned (by trivial),post]
  change (D.pos (.main 0 0) + keyMap (center (-7682,0)) E N (westPoint s)).1 = _
  norm_num [keyMap,world,place,westPoint,quarter,turn,short,E,N,lowerX,center]
  ring

theorem spot_west (g : GridPieces (n+3*m)) (e : (padAt g).1 = -7682) :
    (D.spot (.inl g)).1 = D.lowerX := by
  change 2*((padAt g).1:ℝ) + (D.pos (node g.1)).1 = _
  have h := (carrier_west g.2.property).2.2 e
  rw [D.shift_x ((node_used _).mpr ⟨g.1,rfl⟩),e,h,lowerX,D.pos_main]
  norm_num
  ring

end Design
end VertexDecision.Trace.Build
