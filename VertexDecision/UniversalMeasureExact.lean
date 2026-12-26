import VertexDecision.UniversalMeasureAlign

noncomputable section
namespace VertexDecision.Universal.Measure
open Flare Ten.End UniversalWrite
open Lock.Plate (hand)
open PhysicalHinge (Direct turn turn_view turn_direct shift shift_view shift_direct)
open Ten.World (Pose)
open Branches (Turn)
open Supply.Bank (input)
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option Elab.async false

variable {d δ t : ℝ} {u : ℤ} {x y o v w : V2} {up b : Bool}

open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read unit rate)
open Supply.Bank (climb)
open Brace (Job)
open scoped Classical
set_option synthInstance.maxSize 16384

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {L : ℚ} {h : 0 < u}
    {q : Pull} {a : Turn}

variable {j : Job Q} {i k : Part} {s t' : XY} {Z : Part → Pose}
    {large : 10^9 ≤ u} {big : 40000 ≤ L}

def Joint (j : Job Q) (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (Z : Part → Pose) (i k : Part) (x : V2) :=
  ∃ s t', (Join j h i k s t' ∨ Join j h k i t' s) ∧
    hit j h large big Z i s = x ∧ hit j h large big Z k t' = x

theorem joint (A : Arrangement (rims j h large big) o v (input u j.long) q Z) :
    Joint j h large big Z i k x ↔ Meets v i k (x-o) := by
  constructor
  · rintro ⟨s,t',g,l,r⟩
    rcases g with g|g
    · rw [← l]
      exact (joined A g).2
    rw [← r]
    simpa only [Meets,Pair,or_comm,and_comm] using (joined A g).2
  rintro (⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,p⟩|⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,p⟩)
  · obtain rfl := sub_eq_zero.mp p
    obtain ⟨l,r⟩ := base_mark j h large big
    exact ⟨_,_,Or.inr (base_pin j h),by rw [hit,r,A.start.2],by rw [hit,l,A.start.1]⟩
  · obtain rfl := sub_eq_zero.mp p
    obtain ⟨l,r⟩ := base_mark j h large big
    exact ⟨_,_,Or.inl (base_pin j h),by rw [hit,l,A.start.1],by rw [hit,r,A.start.2]⟩
  · obtain ⟨l,r⟩ := top_mark j h large big
    have xx : o+v = x := by rw [← p]; simp
    exact ⟨_,_,Or.inl (tip_pin j h),by rw [hit,l,A.finish.1,xx],by rw [hit,r,A.finish.2,xx]⟩
  obtain ⟨l,r⟩ := top_mark j h large big
  have xx : o+v = x := by rw [← p]; simp
  exact ⟨_,_,Or.inr (tip_pin j h),by rw [hit,r,A.finish.2,xx],by rw [hit,l,A.finish.1,xx]⟩

theorem contact_iff (A : Arrangement (rims j h large big) o v (input u j.long) q Z)
    (ne : i ≠ k) (x : V2) :
    x ∈ face (rims j h large big) Z i ∩ face (rims j h large big) Z k ↔
      Joint j h large big Z i k x :=
  (A.exact _ _ ne x).trans (joint A).symm

theorem rear_pin (j : Job Q) (h : 0 < u) (up b : Bool) :
    Wire.contact (j.tile h up (.arm b 16)) (j.tile h up (.arm b 17)) (j.pin u up (.arm b 17)) ∈
      (Wire.route u h Q).board.pins := by
  have e := pack j (SocketBlock.list_seam (j.mark u h) (j.pos u) up (.arm b 17) (by nofun))
  exact e

theorem rear_shift (D : Design Q (rate u)) (j : Job Q) (up b : Bool) (q : Pull) :
    startAt D j + jawAt (liftAt D j) q up b =
    Trace.focus j.slot j.num + (if up then ((0,50):V2) else (0,-50)) +
      (if up then D.pos j.slot.right else D.pos j.slot.left) + (hand b*q up b,0) := by
  cases up <;> ext <;> simp [startAt,jawAt,liftAt,climb] <;> ring

end VertexDecision.Universal.Measure
