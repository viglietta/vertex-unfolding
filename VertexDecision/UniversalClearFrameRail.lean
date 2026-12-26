import VertexDecision.UniversalClearFrameDiamond

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

open VertexDecision.Universal.Wire (Sheet route)
variable {h : 0 < u} {M : Sheet u h Q → Motion} {D : Design Q s}

open VertexDecision.Universal.Wire (Frame)

variable {g k : Pt} {v w₁ : V2} {a₁ b₁ c₁ : XY}

theorem link_frame (hu : 0 < u) (c : Lattice.At u c₁ x)
    (a : Lattice.At u a₁ v) (b : Lattice.At u b₁ w₁)
    (p : Slide.Near (3/40) v) (q : Slide.Near (2/40) w₁) :
    Box x (1/8) (samples u (Trunk.frame c₁ a₁ b₁)) := by
  apply samples_box
  intro t ht
  simp only [Trunk.frame,List.mem_cons,List.not_mem_nil,or_false] at ht
  rw [← near_iff]
  simp only [Slide.Near,abs_le] at p q
  rcases ht with rfl|rfl|rfl|rfl <;>
    simp only [((c.sub a).sub b).read_eq hu,((c.add a).sub b).read_eq hu,
      ((c.add a).add b).read_eq hu,((c.sub a).add b).read_eq hu,
      Slide.Near,abs_le,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;>
    repeat' apply And.intro
  all_goals linarith only [p,q]

theorem link_sharp (hu : 0 < u) (a : step g k) :
    Box (realPt (g+k)) (1/8) (samples u (Trunk.link u g k)) := by
  have p := unit_component (Trunk.axis a)
  have q : Slide.Near (3/40) ((((3:ℤ):ℝ)/40) • realPt (k-g)) := by
    simp only [abs_le] at p
    simp [Slide.Near,abs_le,-abs_mul]
    repeat' apply And.intro
    all_goals linarith only [p]
  have r : Slide.Near (2/40) ((((2:ℤ):ℝ)/40) • realPt (Trunk.transverse (k-g))) := by
    simp [realPt,abs_le] at p
    simp [Slide.Near,abs_le,Trunk.transverse,realPt,-abs_mul]
    repeat' apply And.intro
    all_goals linarith only [p]
  have w := link_frame hu (Lattice.grid_ok u (g+k))
    ((Lattice.fortieths_ok u 3).along _) ((Lattice.fortieths_ok u 2).along _) q r
  apply samples_box
  intro x hx
  simp only [Trunk.link,List.mem_cons] at hx
  rcases hx with rfl|rfl|hx
  · rw [(Trunk.ends u g k).1.read_eq hu,← near_iff,sub_right_comm,sub_self,zero_sub]
    simp only [abs_le] at p
    simp [Slide.Near,abs_le,-abs_mul]
    repeat' apply And.intro
    all_goals linarith only [p]
  · rw [(Trunk.ends u g k).2.read_eq hu,← near_iff,add_sub_cancel_left]
    simp only [abs_le] at p
    simp [Slide.Near,abs_le,-abs_mul]
    repeat' apply And.intro
    all_goals linarith only [p]
  exact w _ ⟨x,hx,rfl⟩

theorem Transport.rail (tr : Transport D M) (e : Rail u h Q) :
    Box (realPt (Rail.start e + Rail.stop e) + D.pos (owner (Rail.face e)))
      (1/8) (sheetArea M (.inl (Rail.face e))) := by
  rw [sheetArea,Rail.stock]
  rintro _ ⟨x,hx,rfl⟩
  rw [tr,dist_add_right]
  exact link_sharp h (Rail.adj e) _ hx

end VertexDecision.Universal.Distance
