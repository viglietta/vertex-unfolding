import VertexDecision.UniversalClearFramePins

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

variable {S : Set V2} {c d : V2} {g k : Pt}

def Diamond (c : V2) (S : Set V2) :=
  ∀ x ∈ S, |x.1-c.1| + |x.2-c.2| ≤ (7:ℝ)/8

theorem Diamond.box (a : Diamond c S) : Box c (7/8) S := by
  intro t ht
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (a _ ht),
    (le_add_of_nonneg_left (abs_nonneg _)).trans (a _ ht)⟩

theorem Diamond.hull (a : Diamond c S) : Diamond c (convexHull ℝ S) := by
  let T := {x : V2 | |x.1-c.1| + |x.2-c.2| ≤ (7:ℝ)/8}
  suffices cv : Convex ℝ T from fun _ b =>
    convexHull_min (t:=T) (fun _ h => a _ h) cv b
  rintro x hx y hy p q hp hq k
  change |x.1-c.1| + |x.2-c.2| ≤ (7:ℝ)/8 at hx
  change |y.1-c.1| + |y.2-c.2| ≤ (7:ℝ)/8 at hy
  have e (x y z : ℝ) :
      |p*x + q*y-z| ≤ p*|x-z| + q*|y-z| := by
    rw [show p*x+q*y-z = p*(x-z)+q*(y-z) by linear_combination z*k]
    simpa only [abs_mul,abs_of_nonneg hp,abs_of_nonneg hq] using
      abs_add_le (p*(x-z)) (q*(y-z))
  simp only [T,Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  apply (add_le_add (e _ _ _) (e _ _ _)).trans
  linarith only [mul_le_mul_of_nonneg_left hx hp,mul_le_mul_of_nonneg_left hy hq,k]

theorem Diamond.motion {m : Motion} (a : Diamond c S) (tr : ∀ x, m.go x = x+d) :
    Diamond (c+d) (m.go '' S) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [tr]
  simpa only [Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub] using a x hx

theorem tile_sharp (h : 0 < u) (g : Pt) (use : Pt → Prop) :
    Diamond (center g) (samples u (Trunk.tile u g use)) := by
  rintro _ ⟨p,hp,rfl⟩
  have q : p ∈ Trunk.tips u g use ∨ p ∈ Trunk.core u g := by
    simp only [Trunk.tile] at hp
    split at hp
    · exact .inl hp
    exact List.mem_append.mp hp
  rcases q with q|q
  · obtain ⟨k,t,rfl⟩ := List.mem_map.mp q
    have w := Trunk.near_iff.mp (List.mem_filter.mp t).1
    have e : |(g.1:ℝ)-k.1| + |(g.2:ℝ)-k.2| = 1 := by exact_mod_cast w
    rw [(Trunk.post_ok u g k).read_eq h]
    simp only [Prod.fst_add,Prod.snd_add,add_sub_cancel_left,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,realPt,Prod.fst_sub,Prod.snd_sub,Int.cast_sub,abs_mul,abs_sub_comm (k.1:ℝ),
      abs_sub_comm (k.2:ℝ),← mul_add,e]
    norm_num
  have f : Lattice.LR u (Lattice.fortieths u 8) (1/5) := by
    convert Lattice.fortieths_ok u 8 using 1
    norm_num
  have c := Trunk.middle_ok u g
  have a := f.xy (Lattice.LR.zero u)
  have b := (Lattice.LR.zero u).xy f
  simp only [Trunk.core,Trunk.frame,List.mem_cons,List.not_mem_nil,or_false] at q
  rcases q with rfl|rfl|rfl|rfl <;>
    norm_num [((c.sub a).sub b).read_eq h,((c.add a).sub b).read_eq h,
      ((c.add a).add b).read_eq h,((c.sub a).add b).read_eq h]

theorem Transport.diamond (tr : Transport D M) (v : Block Q) :
    Diamond (center (Block.cell v) + D.pos (owner (Block.face u h v)))
      (sheetArea M (.inl (Block.face u h v))) := by
  rw [sheetArea,Block.stock]
  exact (tile_sharp h _ _).motion (tr _)

end VertexDecision.Universal.Distance
