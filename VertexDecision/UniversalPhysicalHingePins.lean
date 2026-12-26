import VertexDecision.UniversalPhysicalHingeParts

noncomputable section
namespace VertexDecision.Universal.PhysicalHinge
open Flare Trace Trace.Build
open VertexDecision.Universal.Lattice (Member rate read unit)
open Ten Ten.Contact Ten.End
open Lock

variable {d δ s h : ℝ} {p b o l r : V2} {u : ℤ}

def socket (up key : Bool) : Member :=
  if up then if key then .upperKey else .top else if key then .lowerKey else .low

theorem receiver (hu : 0 < u) (z : Slot) (up k : Bool) :
    read u (Wire.forkPin u z up k) ∈ stock d (rate u) h (firstTip (rate u) z) (socket up k) := by
  have t : Lattice.LR u (Lattice.fortieths u 35) (7/8) := by
    convert Lattice.fortieths_ok u 35 using 1
    norm_num
  have a := (Lattice.eight_ok u).xy t
  have f := Lattice.focus_ok u z 3
  have p := Lattice.firstTip_ok hu z
  have q := Lattice.second_ok hu p
  have t := (Lattice.LR.zero u).xy (Lattice.reach_ok hu)
  cases up <;> cases k <;> simp only [Wire.forkPin,socket,stock,ite_true,ite_false,
    Bool.false_eq_true,(f.sub a).read_eq hu,(f.add a).read_eq hu,(p.add t).read_eq hu,
    (q.sub t).read_eq hu]
  · unfold mobile
    convert tip_rear d (rate u^2) (second (firstTip (rate u) z) (rate u)) E N using 1
    ext <;> simp [rear,N]; ring
  · refine ⟨_,Set.mem_range_self 2,?_⟩
    ext <;> simp [leaf,Narrow.profile,second,firstTip,hub,Slide.N]; ring
  · convert tip_rear d (rate u^2) (firstTip (rate u) z) (-E) (-N) using 1
    ext <;> simp [rear,N]; ring
  refine ⟨_,Set.mem_range_self 2,?_⟩
  ext <;> simp [leaf,Narrow.profile,firstTip,hub,Slide.N]; ring

theorem controls (hu : 10^9 ≤ u) (a : Range d (rate u^2)) (z : Slot) (pos : 0 < u)
    (i : Member) (q : XY) (hq : q ∈ Wire.stock u pos z 3 .hinge i) :
    read u q ∈ convexHull ℝ (stock d (rate u) h (firstTip (rate u) z) i) := by
  rcases List.mem_append.mp hq with g|g
  · exact keeps hu a (Lattice.firstTip_ok pos z) _ _ g
  apply subset_convexHull
  cases i <;> try exact (List.not_mem_nil g).elim
  · obtain rfl := List.mem_singleton.mp g
    exact receiver pos z true true
  obtain rfl := List.mem_singleton.mp g
  exact receiver pos z false true

theorem pin_corner (hu : 0 < u) (z : Slot) (e : Pin Member)
    (he : e ∈ (Member.block u (Lattice.firstTip u z)).data.pins) :
    read u e.left ∈ stock d (rate u) h (firstTip (rate u) z) e.src ∧
    read u e.right ∈ stock d (rate u) h (firstTip (rate u) z) e.dst := by
  have a := Lattice.firstTip_ok hu z
  have v := (Lattice.square_ok hu).xy (Lattice.square_ok hu).neg
  simp only [Member.block,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl <;> simp only [stock,Member.diag,v.read_eq hu,
    (Lattice.At.zero u).read_eq hu,a.read_eq hu,(Lattice.second_ok hu a).read_eq hu]
  · exact ⟨tip_pin _ _ _ _ _,(rod_pins _ _ _).1⟩
  · exact ⟨(rod_pins _ _ _).2,(rod_pins _ _ _).1⟩
  exact ⟨(rod_pins _ _ _).2,tip_pin _ _ _ _ _⟩

end VertexDecision.Universal.PhysicalHinge
