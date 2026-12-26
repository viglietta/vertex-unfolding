import VertexDecision.UniversalFabricAxis

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

open Tilt

variable {p q : Pt} {L : ℚ} {u : ℤ} {xs : List XY}

structure Packet (u : ℤ) (xs : List XY) where
  p : Pt
  q : Pt
  edge : step p q
  move : XY
  primary : ∀ z ∈ xs.take 2, ∃ far, z = move + control u p q far
  all : ∀ z ∈ xs, ∃ x ∈ Trunk.link u p q, z = move + x

def grid (u : ℤ) (e : step p q) : Packet u (Trunk.link u p q) where
  p := p
  q := q
  edge := e
  move := 0
  primary := by
    intro z hz
    simp only [Trunk.link,List.take_succ_cons,List.take_zero,List.mem_cons,List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl|rfl
    · exact ⟨false,(zero_add _).symm⟩
    exact ⟨true,(zero_add _).symm⟩
  all := fun z hz => ⟨z,hz,(zero_add _).symm⟩

theorem inject (hu : 0 < u) (o : V2) : Function.Injective (atCorner o (unit u)⁻¹) := by
  intro x y e
  change o + (unit u)⁻¹ • realPt x = o + (unit u)⁻¹ • realPt y at e
  have h := congrArg (fun z : V2 => unit u • z) (add_left_cancel e)
  simp [smul_inv_smul₀ (Lattice.unit_pos hu).ne'] at h
  exact Prod.ext (by simpa [realPt] using congrArg Prod.fst h)
    (by simpa [realPt] using congrArg Prod.snd h)

namespace Packet

variable (d : Packet u xs)

def start (d : Packet u xs) := offset d.p d.q - Lattice.read u d.move
def points (d : Packet u xs) (flip : Bool) (L : ℚ) := (rim d.p d.q flip L).map real2
def old (d : Packet u xs) := atCorner d.start (unit u)⁻¹
def far (d : Packet u xs) (x : XY) := decide (x = d.move + control u d.p d.q true)
def side (d : Packet u xs) (flip : Bool) (L : ℚ) (x : XY) (j : Bool) :=
  real2 (pin d.p d.q flip L (d.far x,some j))

theorem old_move (x : XY) :
    d.old (d.move+x) = atCorner (offset d.p d.q) (unit u)⁻¹ x := by
  ext <;> simp [old,start,atCorner,Lattice.read,realPt] <;> ring

theorem core (flip : Bool) (big : (40000:ℚ) ≤ L) (hu : 0 < u) :
    ∀ x ∈ xs, d.old x ∈ convexHull ℝ (Lock.Plate.corners (d.points flip L)) := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := d.all x hx
  rw [d.old_move]
  exact retained d.edge flip big hu z hz

theorem end_at {x : XY} (h : x ∈ xs.take 2) :
    x = d.move + control u d.p d.q (d.far x) := by
  by_cases e : x = d.move + control u d.p d.q true
  · rw [far,decide_eq_true e]
    exact e
  rw [far,decide_eq_false e]
  obtain ⟨f,t⟩ := d.primary x h
  cases f
  · exact t
  exact (e t).elim

theorem corner (flip : Bool) (big : (40000:ℚ) ≤ L) (hu : 0 < u) {x : XY}
    (h : x ∈ xs.take 2) : d.old x = real2 (pin d.p d.q flip L (d.far x,none)) := by
  rw [main d.edge flip _ big hu,← d.old_move]
  exact congrArg d.old (d.end_at h)

theorem prior (flip : Bool) (big : (40000:ℚ) ≤ L) (hu : 0 < u) {x : XY}
    (h : x ∈ xs.take 2) : d.old x ∈ Lock.Plate.corners (d.points flip L) := by
  rw [d.corner flip big hu h]
  exact List.mem_map_of_mem (assigned _ _ _ _ _)

theorem present (flip : Bool) (L : ℚ) (x : XY) (j : Bool) :
    d.side flip L x j ∈ Lock.Plate.corners (d.points flip L) :=
  List.mem_map_of_mem (assigned _ _ _ _ _)

theorem clear (flip : Bool) (big : (40000:ℚ) ≤ L) (hu : 0 < u) (x : XY) (j : Bool)
    {y : XY} (h : y ∈ xs.take 2) : d.side flip L x j ≠ d.old y := by
  rw [d.corner flip big hu h]
  intro e
  have r := once d.edge flip big (Stock.from_real e)
  cases congrArg Prod.snd r

theorem separate (flip : Bool) (big : (40000:ℚ) ≤ L) {x y : XY} (hx : x ∈ xs.take 2)
    (hy : y ∈ xs.take 2) {j k : Bool} (e : d.side flip L x j = d.side flip L y k) :
    x = y ∧ j = k := by
  obtain ⟨h,g⟩ := Prod.mk.inj (once d.edge flip big (Stock.from_real e))
  exact ⟨(d.end_at hx).trans (by rw [h]; exact (d.end_at hy).symm),Option.some.inj g⟩

end Packet
end VertexDecision.Universal.Fabric

