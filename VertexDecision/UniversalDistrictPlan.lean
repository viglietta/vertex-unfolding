import VertexDecision.UniversalDistrictWindow

noncomputable section
namespace VertexDecision.Universal.District
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read rate Member LeadsOf Address Parts endpiece)
open Distance (Routed Box Bounded near_iff)
open Wire (Sheet route)
open Ten.World (Pose)
open Ten.End (Range)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {D : Design Q (rate u)} {M : Sheet u h Q → Motion} {L : ℚ}
    {z : Slot} {i : Fin 8} {t : Build.Test} {k : Lattice.Parts Q}
    {A B : Set V2} {p x y c l r : V2} {b up key : Bool}
    {s d δ : ℝ} {S : LeadsOf u h Q}

open PhysicalHinge (Direct shift shift_view Installed)
open UniversalWrite (Spread)
open VertexDecision.Universal.Lattice (StationPart blockAt Leads)
variable {large : 10^9 ≤ u} {big : 40000 ≤ L} {a : Address Q} {g : Device.supported a}
    {Z : StationPart a → Pose} {v : StationPart a → V2}

def Contact (h : 0 < u) {a : Address Q} (Z : StationPart a → Pose)
    (j k : StationPart a) (x : V2) :=
  ∃ q ∈ (blockAt u h a).data.pins, ((q.src = j ∧ q.dst = k) ∨ (q.src = k ∧ q.dst = j)) ∧
    (Z q.src).view (read u q.left) = x

def fieldSet (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) {a : Address Q}
    (g : Device.supported a) (Z : StationPart a → Pose) (j : StationPart a) :=
  nominal h large big ⟨a,j⟩ g (Z j)

structure Plan (D : Design Q (rate u)) (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    {a : Address Q} (g : Device.supported a) (Z : StationPart a → Pose)
    (v : StationPart a → V2) : Prop where
  direct : ∀ j, Direct (Z j)
  windows : ∀ j, Window D h large big ⟨a,j⟩ (fieldSet h large big g Z j)
  sockets : ∀ r : Leads u h a, Z (endpiece ⟨a,r⟩).2 = shift (D.pos (Lattice.owner ⟨a,r⟩))
  pins : ∀ q ∈ (blockAt u h a).data.pins, (Z q.src).view (read u q.left) =
      (Z q.dst).view (read u q.right) ∧ v q.src = v q.dst
  clean : ∀ j k, j ≠ k →
    (∀ x, x ∈ convexHull ℝ (fieldSet h large big g Z j) ∩ convexHull ℝ (fieldSet h large big g Z k) ↔
      Contact h Z j k x) ∨
    (∀ x, ¬Contact h Z j k x) ∧
      Spread (fieldSet h large big g Z j) (fieldSet h large big g Z k) (v j) (v k)

theorem hinge_plan (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (small : Bounded D (1/100)) (f : z.used (n+3*m))
    (e : Build.code Q z 3 = some .hinge) {Z : Member → Pose}
    (v : Installed (1/L) u z (D.pos z.left) (D.pos z.right) Z) :
    Plan (a:=Lattice.address f e) D h large big (.inl rfl) Z (fun _ => 0) := by
  obtain ⟨_,w⟩ := v.poses
  refine ⟨w.direct,?_,?_,fun q b => ⟨(v.joints q b).2.2,rfl⟩,?_⟩
  · intro j
    change Member at j
    unfold fieldSet
    rw [placed_hinge]
    exact hinge_window h large big small f e v j
  · rintro (r|r) <;> change Fin 2 at r <;> fin_cases r
    · exact w.side true false
    · exact w.side true true
    · exact w.side false false
    exact w.side false true
  intro j k ne
  change Member at j k
  left
  intro x
  unfold fieldSet
  rw [placed_hinge,placed_hinge]
  exact v.exact _ _ ne x

end VertexDecision.Universal.District
