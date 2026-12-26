import VertexDecision.UniversalDistanceTrunk

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

variable {h : 0 < u} {S : Set V2}

theorem corridors (r : RodKind) (b : Bool) (i : Fin (Wire.extent r)) :
    let x := Wire.way r b i.val
    |x.1| ≤ 4 ∧ 0 ≤ x.2 ∧ x.2 ≤ 46 := by
  revert i
  cases r <;> cases b <;> decide +kernel

def depth (t : Wire.Site Q) := (Wire.way t.1.kind t.1.left t.2.val).2

theorem depth_ok (t : Wire.Site Q) : 0 ≤ depth t ∧ depth t ≤ 46 :=
  (corridors _ _ t.2).2

theorem wire_step (p : Port) (x : Pt) (a : |x.1| ≤ 4) :
    dist (center (Wire.atPort p x)) (center (p.point x.2)) ≤ 8 := by
  rw [← Wire.at_zero,← near_iff]
  have m : |(x.1:ℝ)| ≤ 4 := by exact_mod_cast a
  rw [abs_le] at m
  unfold Wire.atPort
  cases east (poleAt p) <;>
    simp [Slide.Near,center,Pole.ray,abs_le,-abs_mul] <;> repeat' apply And.intro
  all_goals linarith only [m]

def lead : Wire.Extra u h Q → Wire.Site Q
  | .inl (t,_) => t
  | .inr l => Wire.mouth l

def portPosition (t : Wire.Site Q) := center (t.1.port.point (depth t))

theorem fits_lead (e : Wire.Extra u h Q) :
    Box (portPosition (lead e)) 13 (samples u (Wire.parts u h e)) := by
  have line (t : Wire.Site Q) : dist (center (Wire.loc t)) (portPosition t) ≤ 8 :=
    wire_step _ _ (corridors _ _ t.2).1
  rcases e with ⟨t,_|_⟩|l
  · have before := step_box (Wire.edge t)
    have back := (dist_triangle _ _ _).trans (add_le_add before (line t))
    exact (link_box h (Wire.edge t)).transfer back (by norm_num)
  · exact (tile_box h (Wire.loc t) (Wire.uses u h t)).transfer (line t) (by norm_num)
  exact (link_box h (Wire.finish l)).transfer (line (Wire.mouth l)) (by norm_num)

def home {L : ℕ} : Trunk.Piece L → GridPieces L
  | .inl g => g
  | .inr e => trunk e

theorem fits_home (h : 0 < u) {L : ℕ} (feed : Trunk.Feed L) (t : Trunk.Piece L) :
    Box (center (Trunk.place (home t))) 3 (samples u (Trunk.corners u feed t)) := by
  cases t with
  | inl g => exact (tile_box h _ _).mono (by norm_num)
  | inr e => exact link_box h (Trunk.walk_one e)

def owner : Wire.Frame u h Q → Node
  | .inl t => node (Trunk.body t)
  | .inr e => (lead e).1.port.owns

def zone : Wire.Frame u h Q → Band (n+3*m)
  | .inl t => .pad (node (home t).1) (Trunk.place (home t)) (home t).2.property
  | .inr e => .wire _ (lead e).1.use (depth (lead e)) (depth_ok _).1 (depth_ok _).2

theorem owner_used (k : Wire.Frame u h Q) : (owner k).used (n+3*m) := by
  rcases k with t|e
  · exact (node_used _).mpr ⟨Trunk.body t,rfl⟩
  exact Port.support (lead e).1.use

theorem owner_connected (k : Wire.Frame u h Q) :
    (Wire.frame u h Q).joined k (Wire.center u h Q (owner k)) := by
  rcases k with t|⟨a,_|_⟩|l
  · change (Wire.frame u h Q).joined _ (.inl (Trunk.hubAt _ (node (Trunk.body t))))
    rw [Trunk.hub_eq]
    exact (Wire.trunk u h Q).joined (Trunk.joined u (Trunk.mouths Q) t)
  · exact (Wire.line u h a).1
  · exact (Wire.line u h a).2
  change (Wire.frame u h Q).joined _ (Wire.center _ _ _ (Wire.onTap l).port.owns)
  rw [Wire.owns]
  exact Wire.feed l

end VertexDecision.Universal.Distance
