import VertexDecision.UniversalAwningTerminal
import VertexDecision.UniversalDevice
import VertexDecision.UniversalMouthView
import VertexDecision.UniversalMouthPanel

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

open Awning
open Ten.Opening (Allowed Decorated)
variable {e : Distance.Rail u h Q} {a : ℕ → Branches.Turn} {j : Bool}
    {N w : ℕ} {large : 10^9 ≤ u} {big : 40000 ≤ L}

def cable (S : LeadsOf u h Q) := read u ((route u h Q).site S)

def Facing (D : Design Q (rate u)) (k : Lattice.Parts Q) (A : Set V2) :=
  ∀ v : Tap Q, v.port.slot = k.1.val.port.slot → v.port.num = k.1.val.port.num →
    Mouth.within (poleAt v.port) (focus v.port.slot v.port.num + D.pos v.port.owns) A v.kind

structure Window (D : Design Q (rate u)) (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (k : Lattice.Parts Q) (A : Set V2) : Prop where
  bounds : Box (Distance.site k.1) 82 A
  local_ok : Facing D k A
  entrance : ∀ S : LeadsOf u h Q, S.1 = k.1 →
    (endpiece S = k ∧ A = Awning.placed D large big S) ∨
      (endpiece S ≠ k ∧ ∀ x ∈ convexHull ℝ A, 1/2 < dist x (cable S))

theorem cable_pos (S : LeadsOf u h Q) : dist (mid (last S)) (cable S) ≤ 1/8 := by
  have l := unit_component (Trunk.axis (Wire.finish S))
  change dist (realPt (Wire.loc (Wire.mouth S) + Wire.endAt S))
    (read u (Trunk.post u (Wire.endAt S) (Wire.loc (Wire.mouth S)))) ≤ _
  rw [(Trunk.ends _ _ _).2.read_eq h,← near_iff]
  simp [Slide.Near,-abs_mul,abs_le] at l ⊢
  repeat' apply And.intro
  all_goals linarith only [l]

theorem Window.fits (g : Window D h large big k A) :
    (Distance.sheetBand (.inr k : Sheet u h Q)).fits A := g.bounds

theorem Window.distinct {k' : Lattice.Parts Q} (g : Window D h large big k A)
    (f : Box (Distance.site k'.1) 82 B) (e : k.1 ≠ k'.1) :
    Disjoint (convexHull ℝ A) (convexHull ℝ B) :=
  Box.stations (g.bounds.mono (by norm_num)) (f.mono (by norm_num)) e

theorem Window.site (g : Window D h large big k A) (v : Wire.Site Q)
    (f : v.1.port.slot = k.1.val.port.slot) (e : v.1.port.num = k.1.val.port.num) :
    within_site D v A := g.local_ok _ f e

theorem Window.tail (g : Window D h large big k A) (small : Bounded D (1/100))
    (ok : Allowed N L a δ) (len : Awning.Short N L) (ht : w ≤ N+3) (S : LeadsOf u h Q)
    (same : S.1 = k.1) :
    convexHull ℝ (layer D Beam.finalSense L (last S) N a b j w) ∩ convexHull ℝ A =
      if w = N+3 ∧ endpiece S = k then {cable S + D.pos (Lattice.owner S)} else ∅ := by
  rcases g.entrance S same with ⟨e,rfl⟩|⟨e,q⟩
  · by_cases w' : w = N+3
    · subst w
      rw [ite_eq_left ⟨rfl,e⟩]
      exact connection (a:=a) (d:=N) (D:=D) (b:=b) (j:=j) large big S
    rw [ite_eq_right (fun r => w' r.1)]
    exact Set.disjoint_iff_inter_eq_empty.mp (fringes (D:=D) (b:=b) (j:=j) large big S ok (by omega : w ≤ N+2))
  rw [ite_eq_right (fun r => e r.2)]
  apply Set.disjoint_iff_inter_eq_empty.mp
  apply Set.disjoint_left.mpr
  intro x l r
  have b := (layer_bound (e:=last S) (b:=b) (j:=j) (sense:=Beam.finalSense) small ok.toDecorated len ht).hull x l
  exact (q _ r).not_ge ((dist_triangle _ _ _).trans
    ((add_le_add b (cable_pos S)).trans (by norm_num)))

end VertexDecision.Universal.District
