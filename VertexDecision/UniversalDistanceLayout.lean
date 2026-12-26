import VertexDecision.UniversalDistanceControls

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

variable {h : 0 < u} {M : Lattice.Parts Q → Motion}

theorem stretch (hu : 0 < u) (x y : V2) :
    dist (unit u • x) (unit u • y) = unit u * dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (Lattice.unit_pos hu)]

theorem at_scale (hu : 0 < u) (m : Motion) (p : XY) :
    unit u • (reduce (unit u) m).go (read u p) = m.go (realPt p) := by
  have k := (Lattice.unit_pos hu).ne'
  rw [reduce_go (Lattice.unit_pos hu),Lattice.read,smul_inv_smul₀ k,zoom,smul_inv_smul₀ k]

theorem actual (hu : 10^9 ≤ u) (bound : Centered h (scaledM (unit u) M)) (k : Lattice.Parts Q) :
    Box (unit u • site k.1) (unit u*142) (placed (M k) ((layoutData u h Q).corners k)) := by
  rintro _ ⟨q,hq,rfl⟩
  rw [← at_scale h,stretch h]
  exact mul_le_mul_of_nonneg_left
    (bound.cover hu k _ ⟨_,⟨q,hq,rfl⟩,rfl⟩) (Lattice.unit_pos h).le

theorem actual_clear (hu : 10^9 ≤ u) (bound : Centered h (scaledM (unit u) M))
    {k l : Lattice.Parts Q} (ne : k.1 ≠ l.1) :
    Disjoint (convexHull ℝ (placed (M k) ((layoutData u h Q).corners k)))
      (convexHull ℝ (placed (M l) ((layoutData u h Q).corners l))) := by
  apply (actual hu bound k).clear (actual hu bound l)
  rw [stretch h,← mul_add]
  exact mul_lt_mul_of_pos_left (lt_of_lt_of_le (by norm_num) (address_pitch ne)) (Lattice.unit_pos h)

def Local (h : 0 < u) (M : Lattice.Parts Q → Motion) :=
  ∀ p : Address Q, (blockAt u h p).data.rigid (M ∘ Lattice.insertAt p)

theorem restrict (e : (layoutData u h Q).rigid M) : Local h M := by
  intro a
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    exact e.1.1 (p.map (Lattice.insertAt a))
      (List.mem_flatMap.mpr ⟨a,Lattice.jobs_all _,List.mem_map_of_mem hp⟩)
  · intro i j ne
    exact e.1.2 _ _ ((Lattice.insertAt a).injective.ne ne)
  intro w hw
  exact e.2 (Lattice.insertAt a w.1,Lattice.insertAt a w.2)
    (List.mem_flatMap.mpr ⟨a,Lattice.jobs_all _,List.mem_map_of_mem hw⟩)

theorem assemble (hu : 10^9 ≤ u) (bound : Centered h (scaledM (unit u) M))
    (e : Local h M) : (layoutData u h Q).rigid M := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨a,_,g⟩ := List.mem_flatMap.mp hp
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp g
    exact (e a).1.1 w hw
  · rintro ⟨a,i⟩ ⟨b,j⟩ ne
    by_cases v : a = b
    · subst b
      exact (e a).1.2 i j (fun k => ne (congrArg (Sigma.mk a) k))
    exact (actual_clear hu bound (k:=⟨a,i⟩) (l:=⟨b,j⟩) v).mono interior_subset interior_subset
  intro w hw
  obtain ⟨a,_,g⟩ := List.mem_flatMap.mp hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp g
  exact (e a).2 v hv

theorem rigid_iff (hu : 10^9 ≤ u) (bound : Centered h (scaledM (unit u) M)) :
    (layoutData u h Q).rigid M ↔ Local h M := ⟨restrict,assemble hu bound⟩

end VertexDecision.Universal.Distance
