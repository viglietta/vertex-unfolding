import VertexDecision.UniversalWireJoin
import VertexDecision.UniversalTrunkPins

namespace VertexDecision.Universal.Outlet
open Trace Trace.Build Wire

def inside (p : Pt) := |p.1| < 46 ∧ |p.2| < 46 ∧ (0 < p.2 ∨ p = (4,0))

instance insideDec (p : Pt) : Decidable (inside p) := by unfold inside; infer_instance

def number (r : RodKind) (b : Bool) (p : Pt) : ℤ :=
  let x := p.1
  let y := p.2
  match r with
  | .bar => 45-y
  | .compare =>
    if y ≥ 12 then 45-y+x else if x = 2 then 47-y else if y = 3 then 46-x else 47
  | .hinge =>
    if x > 0 then if y = 6 then 47+x else 57-y
    else if b then
      if y ≥ 6 then 45-y-x else if x = -2 then 47-y else 47+x
    else
      if y ≥ 10 then 45-y-x else if x = -2 then 47-y else if y = 6 then 43+x else 49-y

theorem local_ok (r : RodKind) (b : Bool) (i : Fin (extent r)) :
    let p := way r b i.val
    inside p ∧ number r b p = i.val ∧ ∀ k, p ≠ goal r k := by
  revert i
  cases r <;> cases b <;> decide +kernel

theorem way_inj (r : RodKind) (b : Bool) :
    Function.Injective (fun i : Fin (extent r) => way r b i.val) := by
  intro i j eq
  have k := (local_ok r b i).2.1
  change way r b i.val = way r b j.val at eq
  rw [eq,(local_ok r b j).2.1] at k
  exact Fin.ext (Int.ofNat_inj.mp k.symm)

theorem target_ok (r : RodKind) (k : Bool) : inside (goal r k) := by
  cases r <;> cases k <;> decide

theorem at_inj (p : Port) : Function.Injective (atPort p) := by
  intro x y h
  unfold atPort at h
  generalize poleAt p = z at h
  cases z <;> simp [east,Pole.ray,Prod.ext_iff] at h <;> exact Prod.ext (by tauto) (by tauto)

theorem close (p : Port) {x : Pt} (h : inside x) : near 46 (atPort p x) p.base := by
  unfold atPort
  cases poleAt p <;>
    simp [east,Pole.ray,near,inside,abs_eq_max_neg] at h ⊢ <;> omega

theorem not_peer (p : Port) {x y : Pt} (h : inside x) (k : inside y) :
    atPort p x ≠ atPort p.peer y := by
  have e : atPort p.peer y = atPort p (-y) := by
    simp only [atPort,pole_peer,Port.peer_base]
    cases poleAt p <;> simp [east,Build.flip,Pole.ray]
  rw [e]
  intro g
  obtain rfl := at_inj p g
  simp only [inside,Prod.snd_neg,Prod.ext_iff,Prod.fst_neg] at h k
  omega

theorem identify {p q : Port} {x y : Pt} (h : inside x) (k : inside y)
    (e : atPort p x = atPort q y) : p = q ∧ x = y := by
  have a := (close p h).flip
  rw [e] at a
  obtain ⟨v,w⟩ := Port.bands ((a.plus (close q k)).mono (by decide))
  rcases Port.same v w with rfl|rfl
  · exact ⟨rfl,at_inj _ e⟩
  exact (not_peer p h k e).elim

end VertexDecision.Universal.Outlet
