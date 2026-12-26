import VertexDecision.Screens

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Near)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot} {i j : ℕ}
    {a : Fin 8} {t : Test} {b : Bool}


variable {u v p q : Main Q} {w r f g : Pole} {c d : Bool}

def Mask (k : RodKind) (t : Pt) :=
  4 ≤ |t.1| ∨
    if k = .bar then 57 ≤ |t.2| ∨ (|t.1| = 3 ∧ |t.2| = 50)
    else 4 ≤ |t.2| ∨ (|t.1| = 3 ∧ t.2 = 0) ∨ (t.1 = 0 ∧ |t.2| = 3)

instance (k : RodKind) (t : Pt) : Decidable (Mask k t) := by unfold Mask; infer_instance

def Post.localPin (a : Post) (w : Pole) := a.pt + advance a.pt (side a.up w)

theorem head_mask {k : RodKind} {l : Bool} {a : Pole} (o : oriented a k l)
    (i : Head k l) (w : Pole) (x y : ℝ) (d : Bool)
    (bond : (Head.desc x y d i).bonded w = true) :
    Mask k ((Head.location a i).localPin w) := by
  rw [Descriptor.bonded,(Head.same i x y d).1] at bond
  revert i
  cases k
  · cases a <;> cases l <;> cases w <;> decide
  · unfold oriented at o; rw [o]; cases l <;> cases w <;> decide
  · unfold oriented at o; rw [o]; cases l <;> cases w <;> decide

theorem wire_mask {k : RodKind} {l : Bool} {a : Pole} (o : oriented a k l)
    (i : Wire k) (w : Pole) (x y : ℝ) (d : Bool)
    (bond : (Branch.desc x y d (.inl i : Branch k l)).bonded w = true) :
    Mask k (Post.localPin ⟨a.ray (Wire.pos i),a⟩ w) := by
  have h := (Wire.bounds i).1
  cases w <;> try contradiction
  all_goals
    cases k <;> cases a <;> cases l <;> try contradiction
  all_goals
    simp only [RodKind.start] at h
    simp [Mask,Post.localPin,Pole.ray,advance,side,abs_eq_max_neg,flip]
    omega

def relPin (Q : Fin m → Equation (Fin n)) (u : Main Q) (w : Pole) (z : Slot) (a : Fin 8) :=
  (posts Q u).localPin w - ((firstPort z a).base + (firstPort z a).base)

theorem mask_here {p : Tap Q} {i : Branch p.kind p.left} (a : (describe Q (s^4) (.inr ⟨p,i⟩)).bonded w = true) :
    Mask p.kind (relPin Q (.inr ⟨p,i⟩) w p.port.slot p.port.num) := by
  have t (a : Post) :
      (Post.offset p.port.base a).localPin w - ((firstPort p.port.slot p.port.num).base +
        (firstPort p.port.slot p.port.num).base) = a.localPin w := by
    change _ - (p.port.base + p.port.base) = _
    rw [Post.localPin,Post.localPin,Post.offset]
    dsimp only
    cases side a.up w <;> apply Prod.ext <;> simp [advance] <;> ring
  rcases i with i|i
  · rw [relPin,posts,setting,pole_eq]
    refine (congrArg (Mask p.kind) (t ⟨(poleAt p.port).ray (Wire.pos i),poleAt p.port⟩)).mpr ?_
    exact wire_mask p.oriented i w 0 0 false a
  · rw [relPin,posts,setting,t]
    exact head_mask p.oriented i w _ _ _ a

def convertPt (p : Pt) : V2 := (p.1,p.2)

theorem relPin_center (Q : Fin m → Equation (Fin n)) (u : Main Q) (w : Pole) (z : Slot)
    (a : Fin 8) : convertPt (relPin Q u w z a) + focus z a = (posts Q u).pivot w := by
  rw [relPin,Post.localPin,Post.pivot]
  cases side (posts Q u).up w <;> apply Prod.ext <;>
    simp [convertPt,advance,center,focus,firstPort,Port.base,Pole.unit,E,N] <;> ring

def localCenter (Q : Fin m → Equation (Fin n)) (p : Main Q) (z : Slot) (a : Fin 8) :=
  center (pointOf Q p) - focus z a

theorem away_mid (h : Couple Q s u v w r) (z : Slot) (a : Fin 8) (l : solid Q p)
    (x : u ≠ p) (y : v ≠ p) :
    let t := convertPt (relPin Q u w z a)
    let c := localCenter Q p z a
    2 ≤ |t.1 - c.1| ∨ 2 ≤ |t.2 - c.2| := by
  have b := remote_slot h.step (fun e => x (point_unique h.standing l e))
    (fun e => y (point_unique h.other l e))
  rw [←h.midpoint,←relPin_center Q u w z a] at b
  simpa only [localCenter,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,sub_sub_eq_add_sub] using b

end VertexDecision.Trace.Build
