import VertexDecision.UniversalDistanceZones
import VertexDecision.UniversalWireJacks

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

variable {g k : Pt} {v w₁ : V2} {a₁ b₁ c₁ : XY}

theorem point_box (hu : 0 < u) (c : Lattice.At u c₁ x)
    (a : Lattice.At u a₁ v) (b : Lattice.At u b₁ w₁)
    (p : Slide.Near (1/2) v) (q : Slide.Near (1/2) w₁) :
    Box x 1 (samples u (Trunk.frame c₁ a₁ b₁)) := by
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

theorem step_box (a : step g k) : dist (center g) (center k) ≤ 2 := by
  have p := unit_component (Trunk.axis a)
  simp [realPt,abs_le] at p
  rw [← near_iff]
  simp [Slide.Near,center,abs_le,-abs_mul]
  repeat' apply And.intro
  all_goals linarith only [p]

theorem post_box (hu : 0 < u) (a : step g k) :
    dist (read u (Trunk.post u g k)) (center g) ≤ 1 := by
  rw [(Trunk.post_ok u g k).read_eq hu,← near_iff,add_sub_cancel_left]
  have h := unit_component (Trunk.axis a)
  simp only [abs_le] at h
  simp [Slide.Near,abs_le,-abs_mul]
  repeat' apply And.intro
  all_goals linarith only [h]

theorem tile_box (hu : 0 < u) (g : Pt) (use : Pt → Prop) :
    Box (center g) 1 (samples u (Trunk.tile u g use)) := by
  have s : Lattice.LR u (Lattice.fortieths u 8) (1/5) := by
    convert Lattice.fortieths_ok u 8 using 1
    norm_num
  have l := point_box hu (Trunk.middle_ok u g)
    (s.xy (Lattice.LR.zero _)) ((Lattice.LR.zero _).xy s)
    (by norm_num [Slide.Near]) (by norm_num [Slide.Near])
  apply samples_box
  intro p hp
  have q : p ∈ Trunk.tips u g use ∨ p ∈ Trunk.core u g := by
    simp only [Trunk.tile] at hp
    split at hp
    · exact .inl hp
    exact List.mem_append.mp hp
  rcases q with q|q
  · obtain ⟨k,t,rfl⟩ := List.mem_map.mp q
    exact post_box hu (Trunk.near_iff.mp (List.mem_filter.mp t).1)
  exact l _ ⟨p,q,rfl⟩

theorem link_box (hu : 0 < u) (a : step g k) :
    Box (center g) 3 (samples u (Trunk.link u g k)) := by
  have p := unit_component (Trunk.axis a)
  have q : Slide.Near (1/2) ((((3:ℤ):ℝ)/40) • realPt (k-g)) := by
    simp only [abs_le] at p
    simp [Slide.Near,abs_le,-abs_mul]
    repeat' apply And.intro
    all_goals linarith only [p]
  have r : Slide.Near (1/2) ((((2:ℤ):ℝ)/40) • realPt (Trunk.transverse (k-g))) := by
    simp [realPt,abs_le] at p
    simp [Slide.Near,abs_le,Trunk.transverse,realPt,-abs_mul]
    repeat' apply And.intro
    all_goals linarith only [p]
  have w := point_box hu (Lattice.grid_ok u (g+k))
    ((Lattice.fortieths_ok u 3).along _) ((Lattice.fortieths_ok u 2).along _) q r
  have d : dist (realPt (g+k)) (center g) ≤ 1 := by
    simp [realPt,abs_le] at p
    rw [← near_iff]
    simp [Slide.Near,abs_le,realPt,center]
    repeat' apply And.intro
    all_goals linarith only [p]
  apply samples_box
  intro x hx
  simp only [Trunk.link,List.mem_cons] at hx
  rcases hx with rfl|rfl|hx
  · exact (post_box hu a).trans (by norm_num)
  · exact (dist_triangle _ _ _).trans ((add_le_add (post_box hu (Trunk.back a))
      (step_box (Trunk.back a))).trans (by norm_num))
  exact (w.transfer d (by norm_num : (1:ℝ)+1 ≤ 3)) _ ⟨x,hx,rfl⟩

end VertexDecision.Universal.Distance
