import VertexDecision.MainRegion

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Near)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot} {i j : ℕ}
    {a : Fin 8} {t : Test} {b : Bool}


def PartOf (Q : Fin m → Equation (Fin n)) (z : Slot) (a : Fin 8) (d : Device) (u : Main Q) :=
  match d with
  | .check t => ∃ h e l, u = checkedPlate (Q:=Q) (z:=z) (i:=a) (t:=t) h e l
  | .hinge => a=3 ∧ ∃ h e j, u = hFace (Q:=Q) (z:=z) h e j
  | .bar b => a=0 ∧ ∃ h e j, u = bFace (Q:=Q) (z:=z) (b:=b) h e j

variable {u v : Main Q} {d : Device}

theorem PartOf.live (h : PartOf Q z a d u) : z.used (n+3*m) ∧ code Q z a = some d := by
  cases d
  · obtain ⟨p,q,_⟩ := h; exact ⟨p,q⟩
  · obtain ⟨rfl,p,q,_⟩ := h; exact ⟨p,q⟩
  · obtain ⟨rfl,p,q,_⟩ := h; exact ⟨p,q⟩

theorem placements (u : Main Q) :
    (∃ g, u = .inl g) ∨ (∃ p : Tap Q, ∃ i, u = .inr ⟨p,.inl i⟩) ∨
    ∃ z a d, PartOf Q z a d u := by
  induction u using main_cases with
  | grid g => exact Or.inl ⟨g,rfl⟩
  | wire p i => exact .inr (.inl ⟨p,i,rfl⟩)
  | @pair z a t h e l => exact .inr (.inr ⟨z,a,.check t,h,e,l,rfl⟩)
  | @hinge z h e j => exact .inr (.inr ⟨z,3,.hinge,rfl,h,e,j,rfl⟩)
  | @bar z b h e j => exact .inr (.inr ⟨z,0,.bar b,rfl,h,e,j,rfl⟩)

namespace Design
variable (D : Design Q s)

theorem window (h : PartOf Q z a d u) :
    Envelope (firstPort z a) D.F D.W d.kind (D.region u) := by
  cases d
  · obtain ⟨p,q,i,rfl⟩ := h
    rw [D.region_panel]; exact (D.tests_fit p q).inside i
  · obtain ⟨rfl,p,q,i,rfl⟩ := h
    rw [D.region_hinge]; exact (D.bending p q).2.inside i
  · obtain ⟨rfl,p,q,i,rfl⟩ := h
    rw [D.region_bar]; exact (D.bars_ready p q).2.inside i

theorem one_station (h : PartOf Q z a d u) (l : PartOf Q z a d v) (ne : u ≠ v) :
    Apart (D.region u) (D.region v) := by
  cases d
  · obtain ⟨p,q,i,rfl⟩ := h
    obtain ⟨_,_,j,rfl⟩ := l
    rw [D.region_panel,D.region_panel]
    exact (D.tests_fit p q).separate (fun r => ne (by rw [r]))
  · obtain ⟨rfl,p,q,i,rfl⟩ := h
    obtain ⟨_,_,_,j,rfl⟩ := l
    rw [D.region_hinge,D.region_hinge]
    exact (D.bending p q).2.separate (fun r => ne (by rw [r]))
  · obtain ⟨rfl,p,q,i,rfl⟩ := h
    obtain ⟨_,_,_,j,rfl⟩ := l
    rw [D.region_bar,D.region_bar]
    exact (D.bars_ready p q).2.separate (fun r => ne (by rw [r]))

theorem station_clear (h : PartOf Q z a d u) (ne : u ≠ v) : Apart (D.region u) (D.region v) := by
  rcases placements v with ⟨g,rfl⟩|⟨p,i,rfl⟩|⟨y,b,r,j⟩
  · rw [D.region_pad]
    exact backward ((D.window h).pad D.scale D.board (active Q) h.live.1
      (home_used (Q:=Q) (.inl g)) g.2.property)
  · rw [D.region_wire]
    apply (D.window h).wire D.scale D.board h.live.1 p.use (Wire.bounds i)
    change z = p.port.slot → a = p.port.num → _
    rintro rfl rfl
    exact congrArg Device.kind (Option.some.inj (h.live.2.symm.trans p.assigned))
  · by_cases k : z=y ∧ a=b
    · obtain ⟨rfl,rfl⟩ := k
      obtain rfl := Option.some.inj (h.live.2.symm.trans j.live.2)
      exact D.one_station h j ne
    · exact (D.window h).other (D.window j) (small_steps D.scale D.board)
        h.live.1 j.live.1 (or_iff_not_imp_left.mpr fun a b => k ⟨not_not.mp a,b⟩)

theorem main_clear (ne : u ≠ v) : Apart (D.region u) (D.region v) := by
  rcases placements u with ⟨g,rfl⟩|⟨p,i,rfl⟩|⟨_,_,_,h⟩
  · rcases placements v with ⟨r,rfl⟩|⟨q,j,rfl⟩|⟨_,_,_,l⟩
    · rw [D.region_pad,D.region_pad]
      apply pad_disjoint D.scale D.board (active Q)
        (home_used (Q:=Q) (.inl g)) (home_used (Q:=Q) (.inl r)) g.2.property r.2.property
      by_contra! h
      obtain ⟨x,y⟩ := g
      obtain ⟨a,b⟩ := r
      obtain rfl : x = a := node_unique h.1
      obtain rfl : y = b := Subtype.ext h.2
      exact ne rfl
    · rw [D.region_pad,D.region_wire]
      exact wire_pad D.scale D.board _ q.use (home_used (Q:=Q) (.inl g)) (Wire.bounds j) g.2.property
    · exact backward (D.station_clear l ne.symm)
  · rcases placements v with ⟨r,rfl⟩|⟨q,j,rfl⟩|⟨_,_,_,l⟩
    · rw [D.region_pad,D.region_wire]
      exact backward (wire_pad D.scale D.board _ p.use (home_used (Q:=Q) (.inl r))
        (Wire.bounds i) r.2.property)
    · rw [D.region_wire,D.region_wire]
      apply wires_clear D.scale D.board p.use q.use (Wire.bounds i) (Wire.bounds j)
      by_contra! h
      obtain rfl := Tap.unique h.1
      have k : Wire.pos i = Wire.pos j := h.2
      unfold Wire.pos at k
      obtain rfl : i = j := Fin.ext (by omega)
      exact ne rfl
    · exact backward (D.station_clear l ne.symm)
  · exact D.station_clear h ne

end Design
end VertexDecision.Trace.Build
