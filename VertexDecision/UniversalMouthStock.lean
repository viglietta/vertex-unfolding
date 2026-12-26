import VertexDecision.UniversalMouthLink

noncomputable section
namespace VertexDecision.Universal.Mouth
open Flare Trace Trace.Build
open Distance (samples Attached)
open VertexDecision.Universal.Lattice (At Member unit rate read)
open VertexDecision.Universal.Lattice.Member

variable {u : ℤ} {h : 0 < u} {z : Slot} {l r : V2} {M : Member → Motion}

theorem extras (h : 0 < u) (z : Slot) (lo : Slide.Near (1/100) l) (hi : Slide.Near (1/100) r)
    (i : Member) (w : XY) (hw : w ∈ Wire.extra u z .hinge i) :
    window (focus z 3+l) (focus z 3+r) i (read u w + pad l r i) := by
  have a : Lattice.LR u (Lattice.fortieths u 35) (7/8) := by
    convert Lattice.fortieths_ok u 35 using 1
    norm_num
  have k := (Lattice.eight_ok u).xy a
  have f := Lattice.focus_ok u z 3
  cases i <;> simp [Wire.extra] at hw
  all_goals
    subst w
    simp [Wire.forkPin,(f.sub k).read_eq h,(f.add k).read_eq h,window,pad,Slide.Near,abs_le]
      at lo hi ⊢
    constructor <;> linarith only [lo,hi]

theorem controlled (hu : 10^9 ≤ u)
    (e : (block u (Lattice.firstTip u z)).data.rigid M)
    (move : Attached u (block u (Lattice.firstTip u z)) M l r)
    (lo : Slide.Near (1/100) l) (hi : Slide.Near (1/100) r) (i : Member) :
    ∀ x ∈ (scaledM (unit u) M i).go '' samples u (Wire.stock u h z 3 .hinge i),
      window (focus z 3+l) (focus z 3+r) i x := by
  rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
  change w ∈ keep u (Lattice.firstTip u z) i ++ Wire.extra u z .hinge i at hw
  by_cases b : i = .first ∨ i = .last
  · refine joint_clear hu e move lo hi i b ?_
    rcases b with rfl|rfl <;> simpa [Wire.extra] using hw
  obtain ⟨a,c⟩ := not_or.mp b
  have t (x) : (scaledM (unit u) M i).go x = x + pad l r i := by
    cases i
    · exact move.1 _ (.head _) _
    · exact move.2 _ (.head _) _
    · contradiction
    · contradiction
    · exact move.1 _ (.tail _ (.head _)) _
    exact move.2 _ (.tail _ (.head _)) _
  rw [t]
  rcases List.mem_append.mp hw with w|w
  · exact fixed hu z lo hi i a c _ w
  exact extras h z lo hi i _ w

end VertexDecision.Universal.Mouth
