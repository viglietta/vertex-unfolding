import VertexDecision.UniversalBeamAxis

noncomputable section
namespace VertexDecision.Universal.Beam
open Flare Ten.End
open PhysicalHinge (cycle occurs take_map nine ten)
open Lock.Plate (Perimeter)
open Supply.Bank (edge input)
open VertexDecision.Universal.Lattice (At read unit rate)
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option Elab.async false
variable {d δ : ℝ} {u : ℤ} {h : 0 < u}
open Trace.Build (Leads follow)
open Lock.Plate (thin Trail)

variable {k : ℝ}

theorem reaches (k : ℝ) {x : V2} (g : x ∈ Lock.Plate.corners (body (k,100))) :
    ∃ i, pt k i = x := by
  obtain ⟨a,b,rfl⟩ := List.mem_map.mp g
  change a ∈ Lock.Plate.corners (cycle pattern) at b
  rw [occurs] at b
  obtain ⟨i,rfl⟩ := b
  exact ⟨i,rfl⟩

theorem rational (hk : ScalarQ k)
    (x : V2) (hx : x ∈ Lock.Plate.corners (body (k,100))) : rational2 x := by
  obtain ⟨i,rfl⟩ := reaches k hx
  fin_cases i <;> simp only [pt,shapeAt,pattern] <;> scalar_closure

theorem leads (lo : 0 ≤ k) :
    Leads axis 0 (Lock.Plate.corners (body (k,100))) ∧
    Leads (-axis) (k,100) (Lock.Plate.corners (body (k,100))) := by
  constructor
  · intro x hx ne
    obtain ⟨i,rfl⟩ := reaches k hx
    by_cases e : i = 0
    · apply (ne _).elim
      rw [e]; ext <;> norm_num [pt,shapeAt,pattern]
    fin_cases i <;> (first | contradiction | norm_num [pt,shapeAt,pattern,dot2,axis,r]) <;>
      linarith only [lo]
  intro x hx ne
  obtain ⟨i,rfl⟩ := reaches k hx
  by_cases e : i = 3
  · apply (ne _).elim
    rw [e]; ext <;> norm_num [pt,shapeAt,pattern]
  fin_cases i <;> (first | contradiction | norm_num [pt,shapeAt,pattern,dot2,axis,r]) <;>
    linarith only [lo]

theorem fits (lo : 0 ≤ k) (hi : k ≤ 1/10^30) :
    Lens.Fits (body (k,100)) 1 limit (fun _ => limit) axis := by
  have p : 0 < limit := by norm_num [limit,thin]
  refine ⟨exact_axis,length,zero_lt_one,⟨limit,p,tall _,by simp⟩,p,?_⟩
  intro x hx y hy e
  rw [min_self]
  let W := fun a b : V2 => |dot2 axis a-dot2 axis b| < limit
  have g : Trail W (body (k,100)) (pt k 0) :=
    ⟨span lo hi 0,span lo hi 1,span lo hi 2,span lo hi 3,span lo hi 4,span lo hi 5,trivial⟩
  exact follow (boundary (k,100) (by norm_num)) rfl g hx hy e

theorem prototype (hk : ScalarQ k) (lo : 0 ≤ k) (hi : k ≤ 1/10^30) :
    PatternFit (body (k,100)) 1 limit (fun _ => limit) (Lens.applyTo axis) :=
  (fits lo hi).fit (rational hk)

end VertexDecision.Universal.Beam
