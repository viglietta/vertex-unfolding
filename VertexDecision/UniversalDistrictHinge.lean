import VertexDecision.UniversalDistrictStrip

noncomputable section
namespace VertexDecision.Universal.District
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read rate Member LeadsOf Address Parts endpiece)
open Distance (Routed Box Bounded near_iff)
open Wire (Sheet route)
open Ten.World (Pose)
open Ten.End (Range)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {D : Design Q (rate u)} {M : Sheet u h Q → Motion} {L : ℚ}
    {z : Slot} {i : Fin 8} {t : Build.Test} {k : Lattice.Parts Q}
    {A B : Set V2} {p x y c l r : V2} {b up key : Bool}
    {s d δ : ℝ} {S : LeadsOf u h Q}

open PhysicalHinge (Installed socket shift_view)
open Ten.Contact (tipPlate)
variable {mbr : Member} {Z : Member → Pose} {f : z.used (n+3*m)} {e : Build.code Q z 3 = some .hinge}
    {large : 10^9 ≤ u} {big : 40000 ≤ L}

open Ten.End
open PhysicalHinge (leaf stock width sheet)


theorem leaf_ceiling (a : Range d δ) (i : Fin 7) : (leaf d i).2 ≤ 21/25 := by
  fin_cases i <;> norm_num [leaf,Narrow.profile] <;> linarith only [a.small]

theorem tip_floor (a : Range d δ) (i : Fin 9) :
    0 ≤ (tipPlate d δ i).2 ∧ (tipPlate d δ i).2 ≤ 23/8 := by
  obtain ⟨l,q,v,_,_,_⟩ := Ten.Contact.tether_marks d δ
  have m : tipPlate d δ 1 = (-3/20,33/400*d) := by
    simp only [tipPlate,shape,Ten.End.expand,pointed,Ten.End.tether,Ten.End.front,Ten.End.frac,Ten.End.at_zero]
  have f := Device.wide (d:=d) (show Strict (tipPlate d δ) from (pointed_strict a).1)
    (by decide) (by decide) ⟨l,m,q,v⟩
  constructor
  · exact le_trans (mul_nonneg (mul_nonneg (by norm_num) a.pos.le) (abs_nonneg _))
      (f.1.bounds (Set.mem_range_self i)).1
  rcases Ten.Contact.tether_peak a _ (Set.mem_range_self i) with e|e
  · rw [e]
    linarith only [a.low]
  linarith only [a.low,e]

theorem key_strip (a : Range d (s^2)) (lo : Slide.Near (1/100) l)
    (hi : Slide.Near (1/100) r) (up : Bool) (x : V2)
    (m : x ∈ stock d s (width s) (Trace.firstTip s z) (socket up true)) :
    strip (focus z 3) l r (socket up true) (x + if up then l else r) := by
  cases up <;> obtain ⟨_,⟨i,rfl⟩,rfl⟩ := m
  all_goals
    have e := PhysicalHinge.leaf_box a i
    have w := leaf_ceiling a i
    simp [strip,PhysicalHinge.socket,leftX,rightX,floorY,roofY,Trace.firstTip,Slide.N,Universal.hub,Universal.second,
      Slide.Near,abs_le] at lo hi e ⊢
    repeat' first | apply And.intro | linarith only [lo,hi,e,w]

theorem tip_strip (a : Range d (s^2)) (lo : Slide.Near (1/100) l)
    (hi : Slide.Near (1/100) r) (up : Bool) (x : V2)
    (m : x ∈ stock d s (width s) (Trace.firstTip s z) (socket up false)) :
    strip (focus z 3) l r (socket up false) (x + if up then l else r) := by
  cases up <;> obtain ⟨_,⟨i,rfl⟩,rfl⟩ := m
  all_goals
    have e := abs_le.mp (PhysicalHinge.tip_lane a i)
    have w := tip_floor a i
    simp [strip,PhysicalHinge.socket,leftX,rightX,floorY,roofY,Trace.firstTip,Slide.N,Universal.second,
      Slide.Near,abs_le,Ten.Contact.centered,Lock.Plate.world,Lock.place,Lock.E,Lock.N] at lo hi ⊢
    repeat' first | apply And.intro | linarith only [lo,hi,e,w]

end VertexDecision.Universal.District
