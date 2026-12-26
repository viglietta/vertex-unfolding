import VertexDecision.UniversalRegularPose
import VertexDecision.UniversalClearFrameGraph

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000

open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Distance (Block Rail)
open VertexDecision.Universal.Wire (Sheet Frame route)
variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v : Distance.Block Q} {e : Rail u h Q} {x : XY}
set_option synthInstance.maxSize 16384

def socket (e : Rail u h Q) (far : Bool) := if far then Rail.stop e else Rail.start e
def other (e : Rail u h Q) (far : Bool) := if far then Rail.start e else Rail.stop e

theorem adjacent (e : Rail u h Q) (far : Bool) : step (socket e far) (other e far) := by
  cases far
  · exact Rail.adj e
  exact Trunk.back (Rail.adj e)

theorem active (e : Rail u h Q) : Decor.connector (Rail.face e) = true := by
  rcases e with k|s|l <;> rfl

theorem passive (h : 0 < u) (v : Distance.Block Q) : Decor.connector (Block.face u h v) = false := by
  cases v <;> rfl

theorem unique (h : 0 < u) : Function.Injective (Block.face (Q:=Q) u h) := by
  rintro (i|i) (j|j) g <;> simp [Block.face,Wire.tile] at g ⊢ <;> exact g

theorem lines (v : Distance.Block Q) (e : Rail u h Q) (far : Bool) (k : Block.cell v = socket e far) :
    Rail.tip e far = Trunk.post u (Block.cell v) (other e far) := by
  rw [k]
  cases far <;> rfl

def uses (p : Pin (Frame u h Q)) (v : Distance.Block Q) (e : Rail u h Q) (far : Bool) : Prop :=
  Block.cell v = socket e far ∧
  p = if far then Wire.contact (Rail.face e) (Block.face u h v) (Rail.tip e far)
    else Wire.contact (Block.face u h v) (Rail.face e) (Rail.tip e far)

theorem classify {p : Pin (Frame u h Q)} (g : p ∈ (Wire.frame u h Q).pins) :
    ∃ v e far, uses p v e far := by
  rcases List.mem_append.mp g with g|g
  · obtain ⟨i,b,rfl⟩ := List.mem_map.mp g
    obtain ⟨⟨j,f⟩,_,rfl⟩ := List.mem_map.mp b
    cases f
    · exact ⟨.inl (trunk j),.inl j,false,rfl,rfl⟩
    exact ⟨.inl (crown j),.inl j,true,rfl,rfl⟩
  obtain ⟨⟨s,_|_⟩|l,_,rfl⟩ := List.mem_map.mp g
  · let e : Rail u h Q := .inr (.inl s)
    by_cases w : s.2.val = 0
    · refine ⟨.inl s.1.host,e,false,?_,?_⟩
      · change s.1.port.point 46 = Wire.fromAt s
        simp only [Wire.fromAt,Wire.orig,w,ite_true,Wire.at_zero]
      rw [Wire.tie,Wire.support,dite_eq_left w]
      rfl
    refine ⟨.inr (Wire.up s w),e,false,(Wire.before s w).symm,?_⟩
    rw [Wire.tie,Wire.support,dite_eq_right w]
    rfl
  · exact ⟨.inr s,.inr (.inl s),true,rfl,rfl⟩
  exact ⟨.inr (Wire.mouth l),.inr (.inr l),false,rfl,rfl⟩

end VertexDecision.Universal.Regular
