import VertexDecision.Flight

noncomputable section
namespace VertexDecision.Trace
open Flare Lock.Plate VertexDecision.Array
open Slide (Near)

variable {x y : V2} {D E : ℝ} {A B : Set V2}
    {n m L : ℕ} {Q : Fin m → Equation (Fin n)} {s b : ℝ}
    {F W : Bodies} {a : Pt} {v : Node} {p q : Port} {k : ℤ} {r t : RodKind}

theorem zone_gap (ax : ∀ z ∈ A, Near D (z-x)) (by' : ∀ z ∈ B, Near E (z-y))
    (d : ¬ Near (D+E) (x-y)) : Apart A B := by
  have w : x.1+D+E ≤ y.1 ∨ y.1+D+E ≤ x.1 ∨ x.2+D+E ≤ y.2 ∨ y.2+D+E ≤ x.2 := by
    by_contra! bad
    apply d
    simp only [Near,Prod.fst_sub,Prod.snd_sub,abs_le]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  simp only [Near,Prod.fst_sub,Prod.snd_sub,abs_le] at ax by'
  right; right
  rcases w with h|h|h|h
  next =>
    refine ⟨Lock.E,x.1+D,by simp [Lock.E],?_,?_⟩ <;> intro z hz <;> simp [dot2,Lock.E]
    · linarith [ax z hz]
    · linarith [by' z hz]
  next =>
    refine ⟨-Lock.E,-x.1+D,by simp [Lock.E],?_,?_⟩ <;> intro z hz <;> simp [dot2,Lock.E]
    · linarith [ax z hz]
    · linarith [by' z hz]
  next =>
    refine ⟨Lock.N,x.2+D,by simp [Lock.N],?_,?_⟩ <;> intro z hz <;> simp [dot2,Lock.N]
    · linarith [ax z hz]
    · linarith [by' z hz]
  next =>
    refine ⟨-Lock.N,-x.2+D,by simp [Lock.N],?_,?_⟩ <;> intro z hz <;> simp [dot2,Lock.N]
    · linarith [ax z hz]
    · linarith [by' z hz]

def RodKind.limit (r : RodKind) : ℝ := 2*(r.start:ℝ)-1

def Port.Room (p : Port) (F W : Bodies) (r : RodKind) (A : Set V2) :=
  ∀ z ∈ A, Near 70 (z-p.centerAt F W) ∧ dot2 p.outward (z-p.centerAt F W) ≤ r.limit

def Envelope (p : Port) (F W : Bodies) (r : RodKind) (A : Set V2) :=
  p.Room F W r A ∧ p.peer.Room F W r A

theorem Envelope.flip (h : Envelope p F W r A) : Envelope p.peer F W r A := by
  rw [Envelope,Port.peer_twice]
  exact h.symm

theorem Envelope.pad (h : Envelope p F W r A) (scale : Scale s b)
    (H : Board Q F W s b) (act : Port → Prop) (l : p.Used (n+3*m)) (u : v.used (n+3*m))
    (tile : a ∈ carrier (n+3*m) designs v) :
    Apart (movedPad (n+3*m) act v s F W a) A := by
  apply zone_gap (pad_within scale H a act u) (fun z hz => (h.1 z hz).1)
  intro close
  exact free tile p.slot p.num (from_move (small_steps scale H) u (Port.support l)
    (on_pad tile) (Port.central l) (by norm_num) (by norm_num : ((1:ℝ)+70+5)/2 < ((46:ℤ):ℝ)) close)

theorem Envelope.other (h : Envelope p F W r A) (e : Envelope q F W t B)
    (D : Deltas F W L) (l : p.Used L) (u : q.Used L) (diff : p.slot ≠ q.slot ∨ p.num ≠ q.num) :
    Apart A B := by
  apply zone_gap (fun z hz => (h.1 z hz).1) (fun z hz => (e.1 z hz).1)
  intro close
  have w := Port.bands (from_move D (Port.support l) (Port.support u)
    (Port.central l) (Port.central u) (by norm_num)
    (by norm_num : ((70:ℝ)+70+5)/2 < ((400:ℤ):ℝ)) close)
  exact diff.elim (fun ne => ne w.1) (fun ne => ne w.2)

theorem Port.Room.wire (h : p.Room F W r A) (scale : Scale s b)
    (H : Board Q F W s b) (l : p.Used (n+3*m)) (start : r.start ≤ k) :
    Apart A (p.movedWire r s F W k) := by
  refine .inr (.inr ⟨p.outward,dot2 p.outward (p.centerAt F W)+r.limit,?_,?_,?_⟩)
  · intro eq
    have e := p.basis.second
    simp [eq,sq2,dot2] at e
  · intro z hz
    have w := (h z hz).2
    simp only [dot2,Prod.fst_sub,Prod.snd_sub] at w ⊢
    linarith
  · intro z hz
    have w := (Port.wire_projection scale H l hz).1
    have e : (r.start:ℝ) ≤ k := by exact_mod_cast start
    simp only [RodKind.limit,dot2,Prod.fst_sub,Prod.snd_sub] at w ⊢
    linarith

theorem Port.same (u : p.slot=q.slot) (v : p.num=q.num) : q=p ∨ q=p.peer := by
  obtain ⟨a,i,e⟩ := p
  obtain ⟨b,j,f⟩ := q
  simp only at u v
  subst b j
  cases e <;> cases f <;> simp [peer]

theorem Envelope.wire (h : Envelope p F W r A) (scale : Scale s b)
    (H : Board Q F W s b) (l : p.Used (n+3*m)) (u : q.Used (n+3*m))
    (rod : t.wire k) (consistent : p.slot=q.slot → p.num=q.num → r=t) :
    Apart A (q.movedWire t s F W k) := by
  by_cases e : p.slot=q.slot ∧ p.num=q.num
  · obtain rfl := consistent e.1 e.2
    rcases Port.same e.1 e.2 with rfl|rfl
    · exact h.1.wire scale H l rod.1
    · exact h.2.wire scale H u rod.1
  apply zone_gap (fun z hz => (h.1 z hz).1) (Port.wire_within scale H u _ _)
  intro close
  have i := t.bounds.1.trans rod.1
  have j := rod.2
  have w := from_move (small_steps scale H) (Port.support l) (Port.support u)
    (Port.central l) (Port.located u (by omega) (by omega)) (by norm_num)
    (by norm_num : ((70:ℝ)+1+5)/2 < ((39:ℤ):ℝ)) close
  exact e (Port.bands ((w.plus (q.short (show |k| < 46 by rw [abs_of_pos (by omega)]; omega))).mono
    (by decide)))

end VertexDecision.Trace
