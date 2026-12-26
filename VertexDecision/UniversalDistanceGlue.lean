import VertexDecision.UniversalDistanceStock

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

open VertexDecision.Universal.Wire (Sheet route)
variable {h : 0 < u} {M : Sheet u h Q → Motion} {D : Design Q s}

def shiftMotion (u : ℤ) (p : V2) : Motion :=
  ⟨unit u • p,Lock.E,Lock.N,Lock.Plate.axes_std⟩

theorem shift_motion (h : 0 < u) (p x : V2) :
    (reduce (unit u) (shiftMotion u p)).go x = x+p := by
  simp [shiftMotion,Motion.go,Lock.Plate.world,Lock.place,reduce,
    inv_smul_smul₀ (Lattice.unit_pos h).ne',Lock.E,Lock.N,add_comm]

theorem eq_shift (h : 0 < u) {m : Motion} {p : V2}
    (a : ∀ x, (reduce (unit u) m).go x = x+p) : m = shiftMotion u p := by
  have k : (reduce (unit u) m).shift = p := by
    simpa only [Motion.go_zero,zero_add] using a 0
  have l := Motion.direct (a:=(reduce (unit u) m))
    (show VertexDecision.Array.Parallel (reduce (unit u) m).go from
      fun z => by rw [a,VertexDecision.Array.shift,Motion.go_zero,k])
  have x : m.u = Lock.E := ((Motion.vec_e _).symm.trans (l Lock.E))
  have y : m.v = Lock.N := ((Motion.vec_n _).symm.trans (l Lock.N))
  have r : m.shift = unit u • p := by
    rw [← k,reduce]
    exact (smul_inv_smul₀ (Lattice.unit_pos h).ne' _).symm
  clear a k l
  cases m
  simp only at x y r
  subst_vars
  rfl

def integrate (D : Design Q s) (Y : Lattice.Parts Q → Motion) :
    Sheet u h Q → Motion := Sum.elim (fun i => shiftMotion u (D.pos (owner i))) Y

theorem integration (D : Design Q s) (Y : Lattice.Parts Q → Motion) :
    Transport D (integrate (h:=h) D Y) :=
  fun _ x => shift_motion h _ x

theorem ties (e : Wire.Extra u h Q) :
    owner (Wire.tie u h e).src = owner (Wire.tie u h e).dst := by
  rcases e with ⟨a,_|_⟩|l
  · change owner (Wire.support u h a) = a.1.port.owns
    rw [Wire.support]
    split
    · exact a.1.owner_eq
    rfl
  · rfl
  rfl

theorem trunk_ties (t : Trunk.Tie (n+3*m)) :
    owner (.inl (Trunk.tie u t).src : Wire.Frame u h Q) =
    owner (.inl (Trunk.tie u t).dst : Wire.Frame u h Q) := by
  rcases t with ⟨e,_|_⟩ <;> rfl

theorem pin_owners (p : Pin (Wire.Frame u h Q)) (e : p ∈ (Wire.frame u h Q).pins) :
    owner p.src = owner p.dst := by
  rcases List.mem_append.mp e with a|b
  · obtain ⟨p,g,rfl⟩ := List.mem_map.mp a
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp g
    exact trunk_ties t
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp b
  exact ties t

theorem weld_owners (p : Wire.Frame u h Q × Wire.Frame u h Q) (e : p ∈ (Wire.frame u h Q).welds) :
    owner p.1 = owner p.2 := by
  rcases List.mem_append.mp e with a|b
  · obtain ⟨p,g,rfl⟩ := List.mem_map.mp a
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp g
    exact trunk_ties t
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp b
  exact ties t

theorem Transport.same (tr : Transport D M) {i j : Wire.Frame u h Q} (e : owner i = owner j) :
    M (.inl i) = M (.inl j) := by
  rw [eq_shift h (m:=M (.inl i)) (tr i),eq_shift h (m:=M (.inl j)) (tr j),e]

theorem lead_attached (r : Registered D h (M ∘ Sum.inr)) (a : Lattice.LeadsOf u h Q) :
    M (.inr (Lattice.endpiece a)) = shiftMotion u (D.pos (Lattice.owner a)) := by
  apply eq_shift h
  rcases a with ⟨p,i|i⟩
  · exact (r p).1 _ (List.get_mem _ i)
  exact (r p).2 _ (List.get_mem _ i)

theorem Transport.seam (tr : Transport D M) (r : Registered D h (M ∘ Sum.inr))
    (a : Lattice.LeadsOf u h Q) :
    M (.inl ((route u h Q).base a)) = M (.inr (Lattice.endpiece a)) := by
  rw [lead_attached r a,eq_shift h (m:=M (.inl _)) (tr ((route u h Q).base a))]
  exact congrArg (fun v => shiftMotion u (D.pos v)) (Wire.owns a)

end VertexDecision.Universal.Distance
