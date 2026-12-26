import VertexDecision.UniversalMount
import VertexDecision.UniversalTrunkGrid
import VertexDecision.UniversalLatticeCover
import VertexDecision.ConnectorConvex

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

variable {L r t : ℝ} {S : Set V2}

def factor (L : ℝ) := 1/(10*L)

theorem factor_pos (big : 40000 ≤ L) : 0 < factor L := by
  have h : 0 < L := by linarith
  unfold factor
  positivity

theorem scaled (T : Pose) (o : V2) (a : ℝ) (x y : V2) :
    sq2 (embed T o a x - embed T o a y) = a^2 * sq2 (x-y) := by
  rw [← Lock.Plate.world_dist (p := (0:V2)) T.axes x y]
  simp [Lock.Plate.world,embed,sq2,dot2]
  ring

theorem pull (cv : Convex ℝ S) (T : Pose) (o : V2) (a : ℝ) :
    Convex ℝ {z | embed T o a z ∈ S} := by
  intro x hx y hy b c hb hc sum
  have lin : embed T o a (b • x + c • y) = b • embed T o a x + c • embed T o a y := by
    rw [show c = 1-b by linarith]
    ext <;> simp [embed,Lock.place] <;> ring
  change embed T o a _ ∈ S
  rw [lin]
  exact cv hx hy hb hc sum

theorem between (cv : Convex ℝ S) {p q : V2} (hp : p ∈ S) (hq : q ∈ S)
    {a b c : ℝ} (x : a < b) (y : b < c) :
    ((c-b)/(c-a)) • p + ((b-a)/(c-a)) • q ∈ S := by
  have h := sub_pos.mpr (x.trans y)
  exact cv hp hq (div_nonneg (by linarith) h.le) (div_nonneg (by linarith) h.le)
    (by field_simp; ring)

theorem vertical (cv : Convex ℝ S) {a b c x : ℝ} (ha : (x,a) ∈ S)
    (hc : (x,c) ∈ S) (p : a < b) (q : b < c) : (x,b) ∈ S := by
  have h := sub_pos.mpr (p.trans q)
  convert between cv ha hc p q using 1
  ext <;> simp <;> field_simp <;> ring

theorem horizontal (cv : Convex ℝ S) {a b c y : ℝ} (ha : (a,y) ∈ S)
    (hc : (c,y) ∈ S) (p : a < b) (q : b < c) : (b,y) ∈ S := by
  have h := sub_pos.mpr (p.trans q)
  convert between cv ha hc p q using 1
  ext <;> simp <;> field_simp <;> ring

theorem rectangle (h : Fit L r t) (cv : Convex ℝ S)
    (v : ∀ i, plate L r t i ∈ S) {x y : ℝ}
    (hx : -2*L < x ∧ x < L) (hy : -2*L ≤ y ∧ y ≤ -L/2) : (x,y) ∈ S := by
  have l : (-2*L,y) ∈ S := by
    apply vertical cv (a := -5/2*L+2*L*r) (c := -2*L*r) (v 8) (v 1)
    all_goals linarith only [hy.1,hy.2,h.big,h.hi]
  have u : (L,y) ∈ S := by
    apply vertical cv (a := -5/2*L+L*t) (c := -L*t) (v 6) (v 3)
    all_goals linarith only [hy.1,hy.2,h.big,h.hi']
  exact horizontal cv l u hx.1 hx.2

variable {p q : Pt}

def shaft (p q : Pt) : V2 := realPt (q-p)
def across (p q : Pt) : V2 := realPt (Trunk.transverse (q-p))
def hand (flip : Bool) (x : V2) := if flip then -x else x

theorem frame_axes (e : step p q) (flip far : Bool) :
    Slide.Axes (hand flip (across p q)) (hand (!far) (shaft p q)) := by
  have a := Trunk.axis e
  simp [sq2,dot2,realPt] at a
  cases flip <;> cases far <;> constructor <;>
    simp [hand,sq2,dot2,across,shaft,Trunk.transverse,realPt] <;> linarith only [a]

def view (e : step p q) (flip far : Bool) : Pose :=
  ⟨0,_,_,frame_axes e flip far⟩

def tip (p q : Pt) (far : Bool) : V2 :=
  realPt (p+q) + (1/8:ℝ) • hand (!far) (shaft p q)

def center (p q : Pt) (offset : V2) (far : Bool) := offset + tip p q far

def image (e : step p q) (flip far : Bool) (offset : V2) (L : ℝ) (z : V2) :=
  embed (view e flip far) (center p q offset far) (factor L) z

theorem mirror (e : step p q) (flip : Bool) (o : V2) (big : 40000 ≤ L) (z : V2) :
    image e flip true o L z = image e flip false o L (z.1,-5/2*L-z.2) := by
  have lp : 0 < L := by linarith
  ext <;> simp [image,view,center,tip,hand,embed,factor,Lock.place] <;> field_simp <;> ring

theorem reverse (L r t : ℝ) (i : Fin 10) :
    ((plate L r t i).1,-5/2*L-(plate L r t i).2) = plate L r t (Fin.rev i) := by
  fin_cases i <;> norm_num [Fin.rev,plate] <;> ring

end VertexDecision.Universal.Fabric

