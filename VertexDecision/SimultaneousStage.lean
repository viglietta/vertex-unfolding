import VertexDecision.FixedStage
import VertexDecision.WholeFacing
import VertexDecision.TreeCost
import VertexDecision.VertexDegree

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare WallLine Outline Patch Filter _root_.Topology Separation Transverse
open scoped Classical
open Plates DiskSection
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1100000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    {D : A.Parameters} {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
    {δ : ℝ → ℝ} {w : U → ℝ} {B L M ε ρ t h ν depth d r : ℝ}
    {j : A.Tile} {sel : Nonroot j → Fin 3} {S : A.Design sel}
    {G : Links A.Tile (Nonroot j)} {τ : A.Lift sel} {C : Cladding A.WallIndex sel}
local notation "Markers" => UnitDisk A.WallIndex sel
local notation "Joint" => SurfaceE A.WallIndex sel
local notation "V" => D.platform X pos δ S h ν d r
local notation "Floor" => joined S.order (pos d) V C
local notation "RimAt" => rimPos sel (assign (pos d) V C)
local notation "Cut" => splitEdge A.plates.special sel

theorem small_Q {p : ℝ → Prop} (a : ∀ᶠ x : ℝ in 𝓝[>] 0, p x) :
    ∃ x, ScalarQ x ∧ p x := by
  obtain ⟨x,h,q,s⟩ := Cell.choose_small rationals (eventually_nhdsWithin_iff.mp a)
  exact ⟨x,q,s h⟩

def Works (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (w : U → ℝ) (S : A.Design sel) (B L M ε ρ h ν depth d r : ℝ) :=
  D.Fixed X pos δ w S B L M ε ρ h ν depth d r ∧
  ∀ τ C, D.Deck X pos δ S h ν depth d r τ C →
    Facing A sel S.order (D.platform X pos δ S h ν d r) C (DiskArms.tilt M)

theorem Tuned.simultaneous (z : D.Tuned X pos δ w sel B L M t ε ρ)
    (hit : A.plan.Hits G sel) (tree : G.Tree) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ ν : ℝ in 𝓝[>] 0, ∃ S : A.Design sel,
      D.Prepared X pos S ∧
      ∀ᶠ depth : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
        D.Works X pos δ w S B L M ε ρ h ν depth d r := by
  obtain ⟨x,hx⟩ := z.built.centers_exist
  choose plan center order ok using fun o : Ordinary A.WallIndex sel → Bool => hx.prepare o
  have mp : 0 < M := by linarith [z.big]
  have tilt : 0 < DiskArms.tilt M := by unfold DiskArms.tilt; positivity
  have facing := z.built.facing plan (fun o => ⟨center o,order o,ok o⟩) tilt
  have all := eventually_all.mpr fun o => z.fix (ok o) hit tree
  filter_upwards [facing,all] with h a b
  filter_upwards [a,eventually_all.mpr b] with ν c e
  obtain ⟨o,m⟩ := c
  refine ⟨plan o,ok o,?_⟩
  filter_upwards [m,e o] with depth t u
  filter_upwards [t,u] with d k l
  exact l.and k

theorem Tuned.rational (z : D.Tuned X pos δ w sel B L M t ε ρ)
    (hit : A.plan.Hits G sel) (tree : G.Tree) :
    ∃ (S : A.Design sel) (h ν depth d r : ℝ), D.Prepared X pos S ∧
      ScalarQ h ∧ ScalarQ ν ∧ ScalarQ depth ∧ ScalarQ d ∧ ScalarQ r ∧
      D.Works X pos δ w S B L M ε ρ h ν depth d r := by
  obtain ⟨h,qh,k⟩ := small_Q (z.simultaneous hit tree)
  obtain ⟨ν,qn,S,f,m⟩ := small_Q k
  obtain ⟨depth,qp,v⟩ := small_Q m
  obtain ⟨d,qd,u⟩ := small_Q v
  obtain ⟨r,qr,w⟩ := small_Q u
  exact ⟨S,h,ν,depth,d,r,f,qh,qn,qp,qd,qr,w⟩

end VertexDecision.Cap.Pins.Parameters
