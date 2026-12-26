import VertexDecision.Automatic

namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate
open Slide (Axes)

def flip : Pole → Pole
  | .top => .bottom
  | .bottom => .top
  | .right => .left
  | .left => .right

def east : Pole → Pole
  | .top => .right
  | .bottom => .left
  | .right => .bottom
  | .left => .top

def side (up : Pole) : Pole → Pole
  | .top => up
  | .bottom => flip up
  | .right => east up
  | .left => flip (east up)

@[simp] theorem flip_flip (p : Pole) : flip (flip p) = p := by cases p <;> rfl
@[simp] theorem flip_unit (p : Pole) : (flip p).unit = -p.unit := by
  cases p <;> simp [flip,Pole.unit]

theorem advance_flip (p : Pt) (w : Pole) : advance (advance p w) (flip w) = p := by
  cases w <;> simp [advance,flip]

structure Post where
  pt : Pt
  up : Pole
  deriving DecidableEq

namespace Post

def contact (a b : Post) (u v : Pole) :=
  advance a.pt (side a.up u) = b.pt ∧ flip (side a.up u) = side b.up v

instance (a b : Post) (u v : Pole) : Decidable (a.contact b u v) := by unfold contact; infer_instance

def offset (d : Pt) (a : Post) : Post := ⟨a.pt+d,a.up⟩

theorem move {a b : Post} {u v : Pole} (h : a.contact b u v) (d : Pt) :
    (offset d a).contact (offset d b) u v := by
  have eq : advance (a.pt+d) (side a.up u) = advance a.pt (side a.up u) + d := by
    cases side a.up u <;> apply Prod.ext <;> simp [advance] <;> ring
  exact ⟨eq.trans (congrArg (·+d) h.1),h.2⟩

theorem reverse {a b : Post} {u v : Pole} (h : a.contact b u v) : b.contact a v u := by
  obtain ⟨e,t⟩ := h
  simp only [contact,←t,←e,advance_flip,flip_flip,and_self]

noncomputable section

def placeAt (a : Post) := keyMap (center a.pt) (east a.up).unit a.up.unit
def frame (a : Post) (w : Pole) := side a.up (flip w)
def pivot (a : Post) (w : Pole) := center a.pt + (side a.up w).unit

theorem axes (w : Pole) : Axes (east w).unit w.unit := by
  cases w <;> constructor <;> norm_num [sq2,dot2,Pole.unit,east,E,N]

theorem frame_unit (a : Post) (w : Pole) : (a.frame w).unit = -(side a.up w).unit := by
  cases i : a.up <;> cases w <;> simp [frame,side,flip,i,Pole.unit,east]

theorem physical_at (a : Post) (w : Pole) (x : V2) :
    a.placeAt (quarter w x) = physical (a.pivot w) (east (a.frame w)).unit (a.frame w).unit x := by
  cases a with
  | mk p v =>
    cases v <;> cases w <;> apply Prod.ext <;>
      simp [placeAt,keyMap,world,quarter,turn,physical,pivot,frame,east,side,flip,
        Pole.unit,E,N,Lock.place] <;> ring

theorem placeAt_pin (a : Post) (w : Pole) : a.placeAt (quarter w 0) = a.pivot w := by
  rw [physical_at]; simp [physical,Lock.place]

theorem contact_pin {a b : Post} {u v : Pole} (h : a.contact b u v) :
    a.pivot u = b.pivot v := by
  have e (p : Pt) (w : Pole) : center (advance p w) = center p + (2:ℝ) • w.unit := by
    cases w <;> apply Prod.ext <;> simp [center,advance,Pole.unit,E,N] <;> ring
  rw [pivot,pivot,←h.1,←h.2,e,flip_unit,two_smul]; abel

theorem pair {a b : Post} {u v : Pole} (h : a.contact b u v) (z : V2) :
    b.placeAt (quarter v z) =
      physical (a.pivot u) (-(east (a.frame u)).unit) (-(a.frame u).unit) z := by
  have er (w : Pole) : (east (flip w)).unit = -(east w).unit := by
    cases w <;> simp [east,flip,Pole.unit]
  have fr (x y : Pole) : side x (flip y) = flip (side x y) := by cases x <;> cases y <;> rfl
  rw [physical_at,←contact_pin h]
  have f : b.frame v = flip (a.frame u) := by rw [frame,frame,fr,fr,←h.2]
  rw [f,er,flip_unit]

theorem lengths (a : Post) (x y : V2) :
    sq2 (a.placeAt x-a.placeAt y) = (2/5:ℝ)^2*sq2 (x-y) := by
  have d := physical_dist (a.pivot .bottom) (axes (a.frame .bottom)) x y
  simpa only [← physical_at,quarter,id] using d

end
end Post
end VertexDecision.Trace.Build
