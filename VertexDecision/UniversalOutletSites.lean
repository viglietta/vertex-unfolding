import VertexDecision.UniversalOutletLocal

noncomputable section
namespace VertexDecision.Universal.Outlet
open Trace Trace.Build Wire
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (LeadsOf Address blockAt station)
set_option maxRecDepth 4096

variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {hu : 0 < u}

def many (r : RodKind) : ℕ := if r = .hinge then 2 else 1

theorem sides (u : ℤ) (hu : 0 < u) (p : Address Q) :
    (blockAt u hu p).first.length = many p.val.kind ∧
    (blockAt u hu p).last.length = many p.val.kind := by
  suffices h : ∀ d : Device, (station u hu p.val.port.slot p.val.port.num d).first.length =
      many d.kind ∧ (station u hu p.val.port.slot p.val.port.num d).last.length =
      many d.kind from h p.val.dev
  intro d
  cases d <;> exact ⟨rfl,rfl⟩

theorem lead_id {l k : LeadsOf u hu Q} (h : onTap l = onTap k)
    (e : goal (onTap l).kind (Wire.key l) = goal (onTap k).kind (Wire.key k)) : l = k := by
  have number {r : RodKind} {d : ℕ} (w : d = many r) {i j : Fin d}
      (eq : goal r (decide (i.val = 1)) = goal r (decide (j.val = 1))) : i = j := by
    subst d
    revert i j
    cases r <;> decide
  have apart (p q : Address Q) : p.val ≠ q.val.peer := by
    intro eq
    have x := p.property
    rw [eq] at x
    change (!q.val.left) = true at x
    simp [q.property] at x
  rcases l with ⟨p,i|i⟩ <;> rcases k with ⟨q,j|j⟩ <;>
    simp only [onTap,Sum.elim_inl,Sum.elim_inr,Wire.key] at h e
  · obtain rfl := Subtype.ext h
    rw [number (sides u hu p).1 (i:=i) (j:=j) e]
  · exact (apart p q h).elim
  · exact (apart q p h.symm).elim
  have g : p.val = q.val := by simpa only [Tap.peer_twice] using congrArg Tap.peer h
  obtain rfl := Subtype.ext g
  rw [number (sides u hu p).2 (i:=i) (j:=j) e]

theorem loc_inj : Function.Injective (loc (Q:=Q)) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  obtain ⟨e,k⟩ := identify (local_ok p.kind p.left i).1 (local_ok q.kind q.left j).1 h
  obtain rfl := Tap.unique e
  rw [way_inj _ _ k]

theorem end_inj : Function.Injective (endAt (Q:=Q) (hu:=hu)) := by
  intro l k h
  obtain ⟨e,g⟩ := identify (target_ok ..) (target_ok ..) h
  exact lead_id (Tap.unique e) g

theorem no_end (s : Site Q) (l : LeadsOf u hu Q) : loc s ≠ endAt l := by
  intro h
  obtain ⟨e,g⟩ := identify (local_ok s.1.kind s.1.left s.2).1 (target_ok ..) h
  rw [← Tap.unique e] at g
  exact (local_ok ..).2.2 _ g

abbrev Joint (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :=
  Site Q ⊕ LeadsOf u hu Q

def stop : Joint u hu Q → Pt := Sum.elim loc endAt
def start : Joint u hu Q → Pt := Sum.elim fromAt (fun l => loc (mouth l))

theorem leg (a : Joint u hu Q) : step (start a) (stop a) := by
  rcases a with s|l
  · exact edge s
  exact finish l

theorem stop_inj : Function.Injective (stop (Q:=Q) (hu:=hu)) := by
  rintro (s|l) (t|k) h
  · exact congrArg _ (loc_inj h)
  · exact (no_end s k h).elim
  · exact (no_end t l h.symm).elim
  exact congrArg _ (end_inj h)

theorem off_grid {L : ℕ} (a : Joint u hu Q) (g : GridPieces L) : stop a ≠ Trunk.place g := by
  have away {x : Pt} {p : Port} (h : inside x) : atPort p x ≠ Trunk.place g := by
    intro e
    have k := close p h
    rw [e] at k
    exact Trace.free g.2.property p.slot p.num k
  rcases a with s|l
  · exact away (local_ok ..).1
  exact away (target_ok ..)

end VertexDecision.Universal.Outlet
