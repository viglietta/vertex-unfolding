import VertexDecision.UniversalDistanceWire
import VertexDecision.UniversalWireSize

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

variable {h : 0 < u} {M : Lattice.Parts Q → Motion} {D : Design Q s}

theorem fork_point (h : 0 < u) (z : Slot) (b : Bool) :
    dist (read u (Wire.forkPin u z b true)) (focus z 3) ≤ 8 := by
  have a : Lattice.LR u (Lattice.fortieths u 35) (7/8) := by
    convert Lattice.fortieths_ok u 35 using 1
    norm_num
  have k := (Lattice.eight_ok u).xy a
  have l := Lattice.focus_ok u z 3
  cases b <;> norm_num [Wire.forkPin,(l.sub k).read_eq h,(l.add k).read_eq h,← near_iff,Slide.Near]

theorem extra_box (h : 0 < u) (z : Slot) (i : Fin 8) (d : Device)
    (key : d = .hinge → i = 3) (m : Pieces d → Motion) {l t : V2}
    (move : Attached u (Lattice.station u h z i d) m l t)
    (lo : Slide.Near (1/100) l) (hi : Slide.Near (1/100) t) (k : Pieces d) :
    Box (focus z i) 74 ((scaledM (unit u) m k).go '' samples u (Wire.extra u z d k)) := by
  rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
  change q ∈ Wire.extra u z d k at hq
  cases d with
  | check => exact (List.not_mem_nil hq).elim
  | bar => exact (List.not_mem_nil hq).elim
  | hinge =>
    obtain rfl := key rfl
    change Lattice.Member at k
    cases k <;> try exact (List.not_mem_nil hq).elim
    · simp only [Wire.extra,List.mem_singleton] at hq
      subst q
      rw [move.1 _ (.tail _ (.head _))]
      exact (dist_triangle _ _ _).trans ((add_le_add (drift lo) (fork_point h z true)).trans (by norm_num))
    simp only [Wire.extra,List.mem_singleton] at hq
    subst q
    rw [move.2 _ (.tail _ (.head _))]
    exact (dist_triangle _ _ _).trans ((add_le_add (drift hi) (fork_point h z false)).trans (by norm_num))

theorem Registered.stock (hu : 10^9 ≤ u) (b : Bounded D (1/100)) (r : Registered D h M)
    (e : Local h M) (k : Lattice.Parts Q) :
    Box (site k.1) 74 ((scaledM (unit u) M k).go '' samples u (Wire.stockAt u h k)) := by
  rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
  rcases List.mem_append.mp hq with a|a
  · exact r.tight hu b e k _ ⟨_,⟨q,a,rfl⟩,rfl⟩
  obtain ⟨l,t⟩ := endpoints (s:=k.1.val.port.slot) (L:=n+3*m) k.1.val.use
  exact extra_box h _ _ _ (hinge_index k.1) _ (r k.1) (b _ l) (b _ t) k.2 _
    ⟨_,⟨q,a,rfl⟩,rfl⟩

def sheetBand : Wire.Sheet u h Q → Band (n+3*m)
  | .inl i => zone i
  | .inr k => .bay k.1.val.port.slot k.1.val.port.num

def sheetArea (M : Wire.Sheet u h Q → Motion) (k : Wire.Sheet u h Q) :=
  (scaledM (unit u) M k).go '' samples u (Wire.points u h Q k)

def Transport (D : Design Q s) (M : Wire.Sheet u h Q → Motion) :=
  ∀ i : Wire.Frame u h Q, ∀ x,
    (scaledM (unit u) M (.inl i)).go x = x+D.pos (owner i)

theorem shifted_box {S : Set V2} {c v : V2} {m : Motion}
    (h : Box c r S) (move : ∀ x, m.go x = x+v) (d : Slide.Near (1/100) v) :
    Box c (r+1/100) (m.go '' S) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [move]
  exact (dist_triangle _ _ _).trans ((add_le_add (drift d) (h x hx)).trans_eq (add_comm _ _))

theorem Transport.tile {M : Wire.Sheet u h Q → Motion}
    (tr : Transport D M) (b : Bounded D (1/100)) (k : Wire.Backbone Q) :
    Box (center (Trunk.place (home k))) 4 (sheetArea M (.inl (.inl k))) :=
  (shifted_box (fits_home h (Trunk.mouths Q) k) (tr (.inl k))
    (b _ (owner_used (.inl k : Wire.Frame u h Q)))).mono (by norm_num)

theorem Transport.cable {M : Wire.Sheet u h Q → Motion}
    (tr : Transport D M) (b : Bounded D (1/100)) (k : Wire.Extra u h Q) :
    Box (portPosition (lead k)) 14 (sheetArea M (.inl (.inr k))) :=
  (shifted_box (fits_lead k) (tr (.inr k))
    (b _ (owner_used (.inr k : Wire.Frame u h Q)))).mono (by norm_num)

end VertexDecision.Universal.Distance
