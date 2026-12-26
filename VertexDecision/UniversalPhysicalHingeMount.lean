import VertexDecision.UniversalPhysicalHingeLayout

noncomputable section
namespace VertexDecision.Universal.PhysicalHinge
open Flare Trace Trace.Build
open VertexDecision.Universal.Lattice (Member rate read unit)
open Ten Ten.Contact Ten.End
open Lock

variable {d δ s h : ℝ} {p b o l r : V2} {u : ℤ}

open Branches
open Ten.World (Pose)

variable {c : V2} {Z : Member → Pose} {z : Slot}

theorem corrected (d s : ℝ) (o : V2) (a : Bool) :
    let y := if a then (1/2 : ℝ) else -(1/2)
    o + ((y,s^2/20) : V2) ∈ stock d s h o .top ∧
    second o s + ((y,-(s^2/20)) : V2) ∈ stock d s h o .low := by
  obtain ⟨_,_,_,t,_,v⟩ := tether_marks d (s^2)
  cases a
  · refine ⟨⟨_,Set.mem_range_self 5,?_⟩,⟨_,Set.mem_range_self 7,?_⟩⟩
    all_goals simp only [t,v]; ext <;> simp [Contact.centered,Lock.Plate.world,Lock.place,E,N] <;> ring
  refine ⟨⟨_,Set.mem_range_self 7,?_⟩,⟨_,Set.mem_range_self 5,?_⟩⟩
  all_goals simp only [t,v]; ext <;> simp [Contact.centered,Lock.Plate.world,Lock.place,E,N] <;> ring

def block (u : ℤ) (z : Slot) := (Member.block u (Lattice.firstTip u z)).data
def sheet (d h : ℝ) (u : ℤ) (z : Slot) := stock d (rate u) h (firstTip (rate u) z)

theorem Layout.joins (hu : 0 < u) (g : Layout d (rate u) h (firstTip (rate u) z) l r c Z)
    (e : Pin Member) (he : e ∈ (block u z).pins) :
    (Z e.src).view (read u e.left) = (Z e.dst).view (read u e.right) := by
  have a := Lattice.firstTip_ok hu z
  have v := (Lattice.square_ok hu).xy (Lattice.square_ok hu).neg
  have m : Z .top = shift l := g.side true false
  have n : Z .low = shift r := g.side false false
  simp only [block,Member.block,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl <;> simp only [Member.diag,v.read_eq hu,
    (Lattice.At.zero u).read_eq hu,a.read_eq hu,(Lattice.second_ok hu a).read_eq hu,
    m,n,shift_view,g.tip,g.joint,show ((rate u^2,-rate u^2):V2) = lengthVec (rate u) by rfl,g.elbow,g.foot,add_comm]

theorem Layout.contact (hu : 0 < u) (g : Layout d (rate u) h (firstTip (rate u) z) l r c Z)
    (i j : Member) (ne : i ≠ j) (x : V2) :
    x ∈ convexHull ℝ ((Z i).view '' sheet d h u z i) ∩ convexHull ℝ ((Z j).view '' sheet d h u z j) ↔
      ∃ e ∈ (block u z).pins,
        ((e.src = i ∧ e.dst = j) ∨ (e.src = j ∧ e.dst = i)) ∧
        (Z e.src).view (read u e.left) = x := by
  have a := Lattice.firstTip_ok hu z
  have v := (Lattice.square_ok hu).xy (Lattice.square_ok hu).neg
  have m : Z .top = shift l := g.side true false
  unfold sheet
  rw [g.separate i j ne]
  simp only [block,Member.block,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,
    exists_eq_left,Member.diag,v.read_eq hu,a.read_eq hu,m,shift_view,show ((rate u^2,-rate u^2):V2) = lengthVec (rate u) by rfl,g.elbow,g.foot]
  cases i <;> cases j <;> simp [touch,add_comm,eq_comm]

end VertexDecision.Universal.PhysicalHinge
