import VertexDecision.MainClear

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Near)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot} {i j : ℕ}
    {a : Fin 8} {t : Test} {b : Bool}


variable {u v p q : Main Q} {w r f g : Pole} {c d : Bool}

structure Couple (Q : Fin m → Equation (Fin n)) (s : ℝ) (u v : Main Q) (w r : Pole) : Prop where
  standing : solid Q u
  other : solid Q v
  together : home Q u = home Q v
  fit : (posts Q u).contact (posts Q v) w r
  holds : (describe Q (s^4) u).bonded w = true
  second : (describe Q (s^4) v).bonded r = true
  alt : (describe Q (s^4) u).owns w ≠ (describe Q (s^4) v).owns r

theorem Couple.rev (h : Couple Q s u v w r) : Couple Q s v u r w :=
  ⟨h.other,h.standing,h.together.symm,Post.reverse h.fit,h.second,h.holds,h.alt.symm⟩

theorem bond_at (Q : Fin m → Equation (Fin n)) (s : ℝ) (i : Edges Q)
    (x : leftFlag Q i = .face w) (y : rightFlag Q i = .face r) :
    Couple Q s ((graph Q).left i) ((graph Q).right i) w r := by
  obtain ⟨a,b,k⟩ := solid_edge y
  have d := anchors Q i
  have t := matching Q (s^4) i
  rw [x,y] at d t
  obtain ⟨l,h,o⟩ := t
  exact ⟨a,b,k,d,l,h,o⟩

theorem next_to (a : (describe Q (s^4) u).bonded w = true) :
    ∃ v r, Couple Q s u v w r := by
  obtain ⟨x|x,rfl,e⟩ := (filled Q (s^4) u (.face w)).mp a
  · change leftFlag Q x = _ at e
    have h := matching Q (s^4) x
    cases y : rightFlag Q x <;> rw [e,y] at h
    · exact ⟨_,_,bond_at Q s x e y⟩
    all_goals contradiction
  · change rightFlag Q x = _ at e
    have h := matching Q (s^4) x
    cases y : leftFlag Q x <;> rw [e,y] at h
    · exact ⟨_,_,(bond_at Q s x y e).rev⟩
    all_goals contradiction

def pointOf (Q : Fin m → Equation (Fin n)) (u : Main Q) := (posts Q u).pt

theorem Couple.step (h : Couple Q s u v w r) : Trace.step (pointOf Q u) (pointOf Q v) := by
  rw [pointOf,pointOf,←h.fit.1]
  cases side (posts Q u).up w <;> simp [Trace.step,advance]

theorem Couple.midpoint (h : Couple Q s u v w r) :
    (posts Q u).pivot w = pivot (pointOf Q u) (pointOf Q v) := by
  rw [pointOf,pointOf,←h.fit.1,Post.pivot]
  cases side (posts Q u).up w <;> apply Prod.ext <;>
    simp [pivot,center,advance,Pole.unit,E,N] <;> ring

theorem Couple.determines (h : Couple Q s u v w r) (k : Couple Q s u q f g)
    (e : pointOf Q v = pointOf Q q) : w=f := by
  have a : side (posts Q u).up w = side (posts Q u).up f := by
    rw [← dir_back (posts Q u).pt (side (posts Q u).up w),h.fit.1,
      ← dir_back (posts Q u).pt (side (posts Q u).up f),k.fit.1]
    exact congrArg (direction _) e
  generalize (posts Q u).up = t at a
  cases t <;> cases w <;> cases f <;> first | rfl | contradiction

def Usable (Q : Fin m → Equation (Fin n)) (s : ℝ) (u : Main Q) (w : Pole) (c : Bool) :=
  if c then (describe Q (s^4) u).owns w = true else (describe Q (s^4) u).bonded w = true

theorem Usable.active (h : Usable Q s u w c) : (describe Q (s^4) u).bonded w = true := by
  cases c
  · exact h
  · exact Descriptor.owns_bond _ _ h

theorem Usable.short (h : Usable Q s u w c) (no : (describe Q (s^4) u).owns w = false) : c=false := by
  cases c
  · rfl
  · exact (Bool.false_ne_true (no.symm.trans h)).elim

def tagPoint (s : ℝ) (c : Bool) := if c then long s else short s

def placeTag (s : ℝ) (c : Bool) (x : V2) :=
  tagPoint s c + if c then flipX (down s x) else down s x

theorem placeTag_pinned (s : ℝ) (c : Bool) : pinned s (tagPoint s c) (placeTag s c) := by
  refine ⟨by cases c <;> simp [placeTag,down,flipX],?_⟩
  intro x _ y _
  simp only [placeTag,add_sub_add_left_eq_sub]
  cases c
  · exact down_dist s x y
  · rw [←down_dist s x y]
    congr 1
    simp [sq2,dot2,flipX]
    ring

theorem physical_apart {p u v : V2} {A B : Set V2} (a : Slide.Axes u v) (h : Apart A B) :
    Apart (physical p u v '' A) (physical p u v '' B) := by
  have q : physical p u v = world p u v ∘ zoom (2/5) := by
    funext x
    apply Prod.ext <;> simp [physical,zoom,world,place] <;> ring
  rw [q,Set.image_comp,Set.image_comp]
  exact world_apart a (zoom_apart (by norm_num) h)

theorem physical_neg (p u v : V2) (A : Set V2) :
    physical p (-u) (-v) '' A = physical p u v '' Lock.opposite A := by
  rw [Lock.opposite,Set.image_image]
  congr 1
  funext x
  apply Prod.ext <;> simp [physical,place]

namespace Design
variable (D : Design Q s)

def midpoint (u : Main Q) (w : Pole) := (posts Q u).pivot w + D.pos (home Q u)
def fx (Q : Fin m → Equation (Fin n)) (u : Main Q) (w : Pole) := (east ((posts Q u).frame w)).unit
def fy (Q : Fin m → Equation (Fin n)) (u : Main Q) (w : Pole) := ((posts Q u).frame w).unit
def localMap (u : Main Q) (w : Pole) := physical (D.midpoint u w) (fx Q u w) (fy Q u w)
def tagPose (u : Main Q) (w : Pole) (c : Bool) := D.localMap u w ∘ placeTag s c
def screen (u : Main Q) (w : Pole) (c : Bool) := D.tagPose u w c '' tagShape s

theorem tag_pin (u : Main Q) (w : Pole) (c : Bool) :
    physicalPin s (D.localMap u w (tagPoint s c)) (D.tagPose u w c) :=
  (placeTag_pinned s c).physical _ (Post.axes _)

theorem screen_region (u : Main Q) (w : Pole) (c : Bool) :
    tagRegion (D.midpoint u w) (fx Q u w) (fy Q u w) (D.screen u w c) :=
  (D.tag_pin u w c).envelope D.tiny.1 D.tiny.sm (Post.axes _) (by cases c <;> simp [tagPoint])

theorem bonded_map (h : solid Q u) (w : Pole) (x : V2) :
    D.draw u (quarter w x) = D.localMap u w x := by
  rw [D.aligned h,post,Post.physical_at,localMap,midpoint,fx,fy,physical,physical]
  abel

theorem location (h : solid Q u) (w : Pole) :
    D.region u = D.localMap u w '' Side (describe Q (s^4) u) s w := by
  rw [region,←quarter_side _ _ w,Set.image_image]
  exact Set.image_congr fun x _ => D.bonded_map h w x

theorem other_map (h : Couple Q s u v w r) :
    D.localMap v r = physical (D.midpoint u w) (-(fx Q u w)) (-(fy Q u w)) := by
  funext x
  rw [←D.bonded_map h.other,D.aligned h.other,post,Post.pair h.fit]
  simp only [midpoint,fx,fy,physical,h.together]
  abel

end Design
end VertexDecision.Trace.Build
