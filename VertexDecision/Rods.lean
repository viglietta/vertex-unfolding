import VertexDecision.Adapt

noncomputable section
namespace VertexDecision.Trace
open Flare Lock.Plate VertexDecision.Array
open Slide (Axes Near)

inductive RodKind
  | compare | hinge | bar
  deriving DecidableEq

def RodKind.start : RodKind → ℤ
  | .compare => 2
  | .hinge => 3
  | .bar => 30

def RodKind.wire (r : RodKind) (k : ℤ) := r.start ≤ k ∧ k ≤ 45

def RodKind.inward (r : RodKind) (k : ℤ) : Label :=
  if r = .compare ∧ k = 2 then .single else .double

theorem RodKind.bounds (r : RodKind) : 2 ≤ r.start ∧ r.start ≤ 30 := by cases r <;> decide

theorem RodKind.allowed (r : RodKind) (k : ℤ) :
    Allowed (r.inward k) .plain .single .plain := by
  unfold inward
  split <;> unfold Allowed <;> decide

theorem RodKind.inner (r : RodKind) : (r.inward r.start).owns = true ↔ r ≠ .compare := by
  cases r <;> decide

theorem RodKind.path {r : RodKind} {k : ℤ} (h : r.wire k) : r.inward (k+1) = .double := by
  have a := r.bounds.1.trans h.1
  simp [inward,show k+1 ≠ 2 by omega]

def Pole.unit : Pole → V2
  | .top => Lock.N
  | .bottom => -Lock.N
  | .left => -Lock.E
  | .right => Lock.E

def Cardinal (v : V2) := v = Lock.E ∨ v = -Lock.E ∨ v = Lock.N ∨ v = -Lock.N

namespace Port

def outward (p : Port) := if p.left then p.direction.unit else -p.direction.unit
def tangent (p : Port) := -Lock.perp p.outward
def peer (p : Port) : Port := {p with left := !p.left}
def centerAt (p : Port) (F W : Bodies) := moved F W p.owns p.base
def wire (p : Port) (r : RodKind) (s : ℝ) (k : ℤ) :=
  tile s (center (p.point k)) p.tangent p.outward (r.inward k) .plain .single .plain
def movedWire (p : Port) (r : RodKind) (s : ℝ) (F W : Bodies) (k : ℤ) :=
  body F W p.owns '' p.wire r s k

variable {p q : Port} {L n m : ℕ} {r : RodKind} {k l : ℤ} {s b : ℝ}
    {F W : Bodies} {Q : Fin m → Equation (Fin n)} {z : V2}

@[simp] theorem peer_twice (p : Port) : p.peer.peer = p := by simp [peer]
@[simp] theorem peer_base (p : Port) : p.peer.base = p.base := rfl
@[simp] theorem peer_used (p : Port) : p.peer.Used L ↔ p.Used L := Iff.rfl
@[simp] theorem peer_outward (p : Port) : p.peer.outward = -p.outward := by
  unfold peer outward direction
  cases p.left <;> simp
@[simp] theorem peer_tangent (p : Port) : p.peer.tangent = -p.tangent := by
  simp [tangent,Lock.perp]
@[simp] theorem peer_point (p : Port) (k : ℤ) : p.peer.point k = p.point (-k) := by
  unfold peer point direction base
  cases p.left <;> simp

theorem aligned (p : Port) : Cardinal p.outward := by
  unfold outward
  cases p.left <;> cases p.direction <;> simp [Pole.unit,Cardinal]

theorem basis (p : Port) : Axes p.tangent p.outward := by
  unfold tangent
  rcases p.aligned with h|h|h|h <;> rw [h] <;> constructor <;>
    norm_num [sq2,dot2,Lock.perp,Lock.E,Lock.N]

theorem site_at (p : Port) (k : ℤ) :
    center (p.point k) = center p.base + (2*(k:ℝ)) • p.outward := by
  unfold point outward
  cases p.left <;> cases p.direction <;> apply Prod.ext <;>
    simp [center,Pole.unit,Pole.ray,Lock.E,Lock.N] <;> ring

theorem moved_at (p : Port) (F W : Bodies) (k : ℤ) :
    moved F W p.owns (p.point k) = p.centerAt F W + (2*(k:ℝ)) • p.outward := by
  rw [centerAt,moved,moved,site_at]; abel

theorem wire_in (pos : 0 < s) (sm : s ≤ 1/10000)
    (pt : z ∈ p.wire r s k) :
    InSquare (dot2 p.tangent (z-center (p.point k)),dot2 p.outward (z-center (p.point k)))
      (r.inward k) .plain .single .plain := by
  obtain ⟨x,hx,rfl⟩ := pt
  have eq : keyMap (center (p.point k)) p.tangent p.outward x =
      physical (center (p.point k)) p.tangent p.outward (x.1,x.2-5/2) := by
    apply Prod.ext <;> simp [keyMap,world,physical,Lock.place] <;> ring
  rw [eq,(physical_coords _ _ p.basis).1,(physical_coords _ _ p.basis).2]
  rw [show (2*(x.2-5/2)/5) = 2*x.2/5-1 by ring]
  exact (Lock.Plate.inside pos sm hx).square

theorem wire_box (pos : 0 < s) (sm : s ≤ 1/10000) (p : Port) (r : RodKind) (k : ℤ) :
    Within (center (p.point k)) (p.wire r s k) := by
  intro z hz
  have h := (wire_in pos sm hz).near
  unfold tangent at h
  rcases p.aligned with e|e|e|e <;>
    simp [e,Lock.E,Lock.N,Lock.perp,Near,dot2,and_comm,abs_sub_comm] at h ⊢ <;> exact h

theorem wire_within (scale : Scale s b) (BOARD : Board Q F W s b) (use : p.Used (n+3*m))
    (r : RodKind) (k : ℤ) :
    Within (moved F W p.owns (p.point k)) (p.movedWire r s F W k) := by
  rintro _ ⟨z,hz,rfl⟩
  rw [parallel BOARD (support use) z,moved,add_sub_add_right_eq_sub]
  exact wire_box scale.pos scale.small p r k z hz

theorem wire_projection (scale : Scale s b) (BOARD : Board Q F W s b)
    (use : p.Used (n+3*m)) (pt : z ∈ p.movedWire r s F W k) :
    2*(k:ℝ)-1 ≤ dot2 p.outward (z-p.centerAt F W) ∧
      dot2 p.outward (z-p.centerAt F W) ≤ 2*(k:ℝ)+1 := by
  obtain ⟨x,hx,rfl⟩ := pt
  have a := abs_le.mp (wire_in scale.pos scale.small hx).near.2
  rw [parallel BOARD (support use) x]
  have u := p.basis.second
  simp only [site_at,centerAt,moved,sq2,dot2,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,
    Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at a u ⊢
  constructor
  · linear_combination a.1 - 2*(k:ℝ)*u
  · linear_combination a.2 + 2*(k:ℝ)*u

end Port
end VertexDecision.Trace
