import VertexDecision.UniversalWireJoin

namespace VertexDecision.Universal.Wire
open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (LeadsOf along grid factor fortieths arm north)

variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {hu : 0 < u}

def landing (u : ℤ) (p : Port) (r : RodKind) (k : Bool) :=
  Trunk.post u (atPort p (goal r k)) (atPort p (way r p.left (last r k).val))

theorem site_eq (l : LeadsOf u hu Q) :
    (route u hu Q).site l = landing u (onTap l).port (onTap l).kind (key l) := rfl

theorem outer (r : RodKind) (b k : Bool) :
    way r b (last r k).val = goal r k + (0,1) := by
  cases r <;> cases b <;> cases k <;> decide

theorem delta (p : Port) (x : Pt) :
    atPort p (x+(0,1)) - atPort p x = (poleAt p).ray 1 := by
  unfold atPort
  cases poleAt p <;> ext <;> simp [Pole.ray]

theorem offset (u : ℤ) (p : Port) (r : RodKind) (k : Bool) :
    landing u p r k = Lattice.focus u p.slot p.num +
      grid u (along 2 ((east (poleAt p)).ray (goal r k).1 + (poleAt p).ray (goal r k).2)) +
      along (fortieths u 35) ((poleAt p).ray 1) := by
  rw [landing,outer,Trunk.post,delta,Trunk.middle,atPort]
  unfold Lattice.focus
  rw [Port.base]
  ext <;> simp [along,grid] <;> ring

theorem standard (u : ℤ) (p : Port) (r : RodKind) (k : Bool) (e : goal r k = (0,1)) :
    landing u p r k = Lattice.focus u p.slot p.num + along (arm u) ((poleAt p).ray 1) := by
  rw [offset,e]
  have zero : (east (poleAt p)).ray 0 = 0 := by cases east (poleAt p) <;> rfl
  rw [show ((0,1):Pt).1 = 0 from rfl,zero,zero_add]
  ext <;> simp [grid,along,arm,fortieths,Lattice.factor,Bar.scale] <;> ring

theorem checked {z : Slot} {i : Fin 8} {t : Build.Test} (h : Build.code Q z i = some (.check t)) :
    i ≠ 3 ∧ (z.swap = true → i.val < 3) := by
  constructor
  · rintro rfl
    cases z <;> simp [Build.code,testPin,pair] at h
    split at h <;> simp at h
  cases z <;> simp only [Slot.swap,Build.code,testPin,pair] at h ⊢
  all_goals intro e
  all_goals try contradiction
  all_goals split_ifs at h <;> first | omega | simp_all

theorem normal {z : Slot} {i : Fin 8} {t : Build.Test}
    (h : Build.code Q z i = some (.check t)) (b : Bool) :
    (poleAt ⟨z,i,b⟩).ray 1 = if b then -Lattice.side z i else Lattice.side z i := by
  obtain ⟨f,g⟩ := checked h
  clear h
  cases e : z.swap <;> rw [e] at g <;> fin_cases i
  all_goals first | exfalso; exact f rfl | (solve | have w := g rfl; simp at w) |
    cases b <;> simp [poleAt,Port.direction,choice,designs,Lattice.side,
      Lattice.transverse,e,Lattice.north,Lattice.east,Pole.ray,Build.flip,Pole.swap]

theorem panel_end (p : Tap Q) {t : Build.Test} (h : p.dev = .check t) (k : Bool) :
    landing u p.port p.kind k =
      if p.left then Lattice.focus u p.port.slot p.port.num -
        along (arm u) (Lattice.side p.port.slot p.port.num)
      else Lattice.focus u p.port.slot p.port.num +
        along (arm u) (Lattice.side p.port.slot p.port.num) := by
  have c := p.assigned.trans (congrArg some h)
  rw [standard _ _ _ _ (by rw [Tap.kind,h]; rfl)]
  have e : (poleAt p.port).ray 1 =
      if p.left then -Lattice.side p.port.slot p.port.num else Lattice.side p.port.slot p.port.num :=
    normal c p.left
  rw [e]
  split <;> ext <;> simp [along,sub_eq_add_neg]

end VertexDecision.Universal.Wire
