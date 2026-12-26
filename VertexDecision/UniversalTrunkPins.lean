import VertexDecision.UniversalTrunkForest
import VertexDecision.Occupancy

noncomputable section
namespace VertexDecision.Universal.Trunk
open Trace Trace.Build
open VertexDecision.Array.Spine (Body)
open VertexDecision.Universal.Lattice (unit_pos)
set_option maxRecDepth 4096

variable {u : ℤ} {p q r s : Pt} {L : ℕ}

theorem post_inj (hu : 0 < u) (a : step p q) (b : step r s)
    (eq : post u p q = post u r s) : p = r ∧ q = s := by
  have h := (post_ok u p q).real
  rw [eq,(post_ok u r s).real] at h
  have g := (smul_right_injective _ (unit_pos hu).ne') h
  have k := congrArg Prod.fst g
  have l := congrArg Prod.snd g
  simp [center,realPt] at k l
  have f : 16*p.1+7*(q.1-p.1) = 16*r.1+7*(s.1-r.1) := by
    apply Int.cast_injective (α:=ℝ)
    push_cast
    linarith only [k]
  have t : 16*p.2+7*(q.2-p.2) = 16*r.2+7*(s.2-r.2) := by
    apply Int.cast_injective (α:=ℝ)
    push_cast
    linarith only [l]
  simp only [step,abs_eq_max_neg] at a b
  exact ⟨Prod.ext (by omega) (by omega),Prod.ext (by omega) (by omega)⟩

theorem place_inj : Function.Injective (place (L:=L)) := by
  rintro ⟨v,a⟩ ⟨w,b⟩ h
  change a.val = b.val at h
  have k : node v = node w := by
    by_contra ne
    apply carrier_apart ne a.property b.property
    rw [h]
    simp [near]
  obtain rfl := node_unique k
  exact congrArg (Sigma.mk _) (Subtype.ext h)

def portOf (e : LatticeEdges L) (b : Bool) : GridPieces L :=
  ⟨e.1,atSide (lattice e.1) e.2 b⟩

theorem post_eq (u : ℤ) (e : LatticeEdges L) (b : Bool) :
    (tie u (e,b)).left = post u (place (portOf e (!b))) (place (portOf e b)) := by
  cases b <;> rfl

theorem port_step (e : LatticeEdges L) (b : Bool) :
    step (place (portOf e (!b))) (place (portOf e b)) := by
  simpa only [Bool.not_not,place,portOf] using (lattice_step e.2 (!b))

theorem pin_inj (hu : 0 < u) : Function.Injective (fun t : Tie L => (tie u t).left) := by
  rintro ⟨⟨v,e⟩,a⟩ ⟨⟨w,f⟩,b⟩ h
  simp only [post_eq] at h
  obtain ⟨l,r⟩ := post_inj hu (port_step ..) (port_step ..) h
  obtain rfl : v = w := congrArg Sigma.fst (place_inj r)
  obtain ⟨rfl,rfl⟩ := both_unique (G:=lattice v) (i:=e) (j:=f) (b:=a) (c:=b)
    (selected_tree ..) (Subtype.ext r) (Subtype.ext l)
  rfl

variable {n m : ℕ} {Q : Fin m → VertexDecision.Array.Equation (Fin n)}

def outlet (u : ℤ) (t : Tap Q) := post u (t.port.point 46) (t.port.point 45)

theorem outlet_inj (hu : 0 < u) : Function.Injective (outlet (Q:=Q) u) := by
  intro t v h
  have eq := (post_inj hu (back (t.port.next 45)) (back (v.port.next 45)) h).1
  exact Tap.unique (Port.unique (by decide) (by decide) (by decide) (by decide) eq).1

theorem outlet_clear (hu : 0 < u) (t : Tap Q) (a : Tie L) :
    outlet u t ≠ (tie u a).left := by
  obtain ⟨e,b⟩ := a
  rw [post_eq]
  intro h
  have eq := (post_inj hu (back (t.port.next 45)) (port_step e b) h).2
  apply t.port.unused (L:=L) (v:=node e.1) (by decide : |(45:ℤ)| < 46)
  rw [eq]
  exact (portOf e b).2.property

end VertexDecision.Universal.Trunk
