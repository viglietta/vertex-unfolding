import VertexDecision.UniversalCompactConvex

noncomputable section
namespace VertexDecision.Universal.Compact
open Flare Regular
open Lock.Plate (StrictSide Perimeter Trail Along)
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
set_option Elab.async false

variable {d : ℝ} {M : Mask} {i : Fin 4} {x y : V2}

open Regular.Space
abbrev flat (x y : V2) := Space.Gap (some false) (some false) none (some true) x y

theorem room (s : Regular.Small d) : Trail flat (shape d) (apex d) := by
  have old := Space.around (a:=some false) (b:=some false) (c:=none) (e:=some true) s
  simp only [Regular.tile,Trail] at old
  obtain ⟨_,a,b,c,f,g,h,k,l,m,n,o,_,_⟩ := old
  have ⟨lo,hi⟩ := estimate s
  have p := s.pos
  have q := s.cap
  refine ⟨.inr ?_,a,b,c,f,g,h,k,l,m,n,.inr ?_,trivial⟩
  all_goals
    norm_num [Free,Near,abs_lt,apex,turn,pin,spin,Narrow.side,Narrow.profile,Fin.reduceSub]
    grind

def liftPt (i : Fin 4) (x : V2) := move (spin i x)

theorem carry {i : Fin 4} (h : Good M i) {x y : V2} (e : flat x y) :
    Space.Gap (M 0) (M 1) (M 2) (M 3) (spin i x) (spin i y) := by
  obtain ⟨a,b,c,f⟩ := h
  fin_cases i <;> norm_num [Fin.reduceAdd] at a b c f <;> rw [a,b,c,f]
  · exact e
  · exact Space.rot e
  · exact Space.rot (Space.rot e)
  exact Space.rot (Space.rot (Space.rot e))

theorem in_cut {z : V2} : z ∈ Lock.Plate.corners (cut d i) ↔
    ∃ p ∈ shape d, liftPt i p = z := by
  change z ∈ cut d i ↔ _
  simp [cut,List.map_map,liftPt]

theorem allpins (i k : Fin 4) : Regular.contact k ∈ Lock.Plate.corners (cut d i) := by
  rw [in_cut]
  refine ⟨spin (k-i) pin,pins d _,?_⟩
  have add (a b : Fin 4) : spin a (spin b pin) = spin (a+b) pin := by
    fin_cases a <;> fin_cases b <;> simp [spin,turn,pin,Fin.reduceAdd]
  rw [liftPt,add,add_sub_cancel]
  rfl

theorem width_cut (d : ℝ) (i : Fin 4) : ExceedsWidth (Lock.Plate.corners (cut d i)) 1 := by
  intro v h
  by_contra! bad
  have p := allpins (d:=d) i 0
  have q := allpins (d:=d) i 1
  have r := allpins (d:=d) i 2
  have t := allpins (d:=d) i 3
  have g := bad _ q _ t
  have u := bad _ t _ q
  have j := bad _ r _ p
  have k := bad _ p _ r
  norm_num [Regular.contact,spin,move,turn,pin,dot2] at g u j k
  have w := mul_nonneg (show 0 ≤ 4/7-v.1 by linarith) (show 0 ≤ 4/7+v.1 by linarith)
  have t' := mul_nonneg (show 0 ≤ 4/7-v.2 by linarith) (show 0 ≤ 4/7+v.2 by linarith)
  unfold sq2 dot2 at h
  linarith only [w,t',h]

theorem drawn (s : Regular.Small d) (i : Fin 4) : Perimeter (cut d i) := by
  refine ⟨Lock.Plate.wide_three (width_cut d i) zero_lt_one,liftPt i (apex d),rfl,?_⟩
  unfold cut
  rw [List.map_map]
  apply Trail.map (move ∘ spin i) _ (loop s)
  intro x y e z hz
  obtain ⟨p,u,rfl⟩ := in_cut.mp hz
  rcases e p u with rfl|rfl|t
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  right; right
  simp only [liftPt,Function.comp_apply,move,sub_sub_sub_cancel_right]
  fin_cases i <;> simp [spin,turn,Lock.det] at * <;> linarith only [t]

end VertexDecision.Universal.Compact
