import VertexDecision.TuneCost
import VertexDecision.TwinTilt

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Tilt Parameters
open scoped Classical
set_option synthInstance.maxSize 16384

def baseBits (n b : ℕ) :=
  n+5 + radiusBits n (45*b) (4*b) + treeBits n (45*b) (4*b) (4*b) 1

def fixedBits (n b : ℕ) := baseBits n b + tuneBits (baseBits n b) (45*b) (4*b)

theorem baseBits_low (n b : ℕ) : n+5 ≤ baseBits n b := by unfold baseBits;omega

theorem fixedBits_low (n b : ℕ) : n+5 ≤ fixedBits n b :=
  (baseBits_low _ _).trans (Nat.le_add_right _ _)

theorem fixedBits_mono {n m b d : ℕ} (x : n ≤ m) (y : b ≤ d) :
    fixedBits n b ≤ fixedBits m d := by
  have l : baseBits n b ≤ baseBits m d := by
    unfold baseBits radiusBits treeBits placeBits layoutBits Tilt.planBits frameBits
    gcongr
  exact Nat.add_le_add l (tuneBits_mono l (by omega) (by omega))

variable {U K R : Type} {A : Pins U K R} [Fintype U] [Fintype K] [Fintype R]
variable {task : Prop} {n b : ℕ} {C M : R → P2} {F : U → P2} {w : U → ℝ}
variable {j : A.Tile} {d d' : ℝ} {s : Seeds}

namespace PricedData
variable (data : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b)
include data capacity

omit [Fintype K] data in
theorem radius_base : radiusBits n (Fintype.card R) (Fintype.card U) ≤ baseBits n b := by
  have m : radiusBits n (Fintype.card R) (Fintype.card U) ≤ radiusBits n (45*b) (4*b) := by
    unfold radiusBits
    gcongr <;> omega
  unfold baseBits
  omega

include A in
omit data in
theorem tree_base (a : ℕ) (ha : a ≤ 1) :
    treeBits n (Fintype.card R) (Fintype.card U) (Fintype.card K) a ≤ baseBits n b := by
  have t := A.graph.tree_card (A.owner A.root) A.tree
  have e := treeBits_mono (n := n) (r := Fintype.card R) (r' := 45*b) (u := Fintype.card U)
    (u' := 4*b) (e := Fintype.card K) (e' := 4*b) (by omega) (by omega) (by omega) a
  have m : treeBits n (45*b) (4*b) (4*b) a ≤ treeBits n (45*b) (4*b) (4*b) 1 := by
    unfold treeBits placeBits layoutBits Tilt.planBits
    gcongr
  exact (e.trans m).trans (Nat.le_add_left _ _)

omit [Fintype K] data in
theorem radius_le : radiusBits n (Fintype.card R) (Fintype.card U) ≤ fixedBits n b :=
  (radius_base (n := n) capacity).trans (Nat.le_add_right _ _)

include A in
omit data in
theorem tree_le (a : ℕ) (ha : a ≤ 1) :
    treeBits n (Fintype.card R) (Fintype.card U) (Fintype.card K) a ≤ fixedBits n b :=
  (tree_base (A := A) (n := n) capacity a ha).trans (Nat.le_add_right _ _)

theorem fixed_radius : SmallRat (fixedBits n b) (A.radius (real2 ∘ C)) :=
  data.radius.mono (radius_le (n := n) capacity)

theorem fixed_position (x : A.Bottom) :
    SmallRat2 (fixedBits n b) (A.view M F 0 x) ∧ SmallRat3 (fixedBits n b) (A.solid M F 0 x) := by
  have c := tree_le (A := A) (n := n) capacity 0 (by decide)
  have h := data.position (SmallRat.zero 0) x
  exact ⟨h.1.mono c,h.2.mono c⟩

theorem fixed_twin (h : Twin s 1 d d') (x : A.Bottom) :
    Twin2 s (fixedBits n b) (A.view M F d x) (A.view M F d' x) ∧
    Twin3 s (fixedBits n b) (A.solid M F d x) (A.solid M F d' x) := by
  have c := tree_le (A := A) (n := n) capacity 1 le_rfl
  have q := A.position_twin h data.normal data.rotated x
  exact ⟨q.1.mono c,q.2.mono c⟩

theorem tune (sel : Nonroot j → Fin 3) :
    ∃ (D : A.Parameters) (L m t ε ρ : ℝ),
      D.Tuned (A.view M F) (A.solid M F) Tilt.scale w sel (A.radius (real2 ∘ C)) L m t ε ρ ∧
      D.TuneCost (fixedBits n b) L m t ε ρ := by
  have x (i : A.Bottom) := data.position (SmallRat.zero 0) i
  have k := tree_base (A := A) (n := n) capacity 0 (by decide)
  obtain ⟨D,L,m,t,ε,ρ,g,e⟩ := tune_cost data.upright sel (fun i => (x i).1.mono k)
    (fun i => (x i).2.mono k) (fun u => (data.width u).mono ((Nat.le_add_right n 5).trans
      (baseBits_low _ _))) (data.radius.mono (radius_base (n := n) capacity))
  exact ⟨D,L,m,t,ε,ρ,g,e.mono ((tuneBits_mono le_rfl (by omega) (by omega)).trans
    (Nat.le_add_left _ _))⟩

end PricedData
end VertexDecision.Cap.Pins
