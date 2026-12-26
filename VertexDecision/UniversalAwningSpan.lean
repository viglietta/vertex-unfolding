import VertexDecision.UniversalAwningSquare


noncomputable section
namespace VertexDecision.Universal.Awning
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Wire (Sheet route)
open VertexDecision.Universal.Lattice (unit read)
open VertexDecision.Universal.Distance (Block Rail Box)
open Ten.World (Pose)
open Ten.Opening (Roof)
open scoped Classical
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {v w : Distance.Block Q} {e f : Rail u h Q}
    {x : XY} {p q : Pt} {i k : Sheet u h Q}


open Branches Ten.Opening
variable {d l : ℕ} {r δ : ℝ} {a : ℕ → Turn} {b j : Bool}
    {sense : Sheet u h Q → Bool} {z : V2}

def Short (d : ℕ) (r : ℝ) := (3*d+11:ℝ) ≤ r/4

theorem short (d : ℕ) (g : 10000 * ((d:ℝ)+1) ≤ r) : Short d r := by
  unfold Short
  linarith only [g,Nat.cast_nonneg (α:=ℝ) d]

def Rect (r : ℝ) (z : V2) :=
  |z.1| ≤ 9/4*r ∧ -5/2*r-6 ≤ z.2 ∧ z.2 ≤ 6

theorem hub_rect (big : 40000 ≤ r) : ∀ z ∈ Ten.Opening.center r, Rect r z := by
  rintro _ ⟨i,rfl⟩
  have f := (Ten.Connector.design big).1
  fin_cases i <;> norm_num [Ten.Connector.plate,Rect,abs_le,-abs_mul] <;>
    repeat' first | apply And.intro | linarith only [big,f.lo,f.hi,f.lo',f.hi',f.p,f.u,f.p',f.u']

theorem row_rect (ok : Decorated d r a) (len : Short d r) (m : l ≤ d+2) :
    ∀ z ∈ copy d r a b j l, Rect r z := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨l,h,t,v⟩ := ok.span j _ m _ hx
  unfold Short at len
  cases j <;> cases b <;>
    simp only [Rect,abs_le,Ten.Opening.side,Ten.Opening.reflect,Bool.false_eq_true,ite_false,
      ite_true,id_eq,Narrow.signX,reach] at l h ⊢ <;>
    repeat' first | apply And.intro | linarith only [l,h,t,v,len,ok.big]

theorem Rect.dims (g : Rect r z) (big : 40000 ≤ r) :
    |Fabric.factor r*z.1| ≤ 9/40 ∧ |1/8+Fabric.factor r*z.2| ≤ 63/500 := by
  have p : 0 < r := by linarith
  obtain ⟨a,b,c⟩ := g
  rw [abs_le] at a
  simp only [abs_le,Fabric.factor]
  repeat' apply And.intro
  all_goals field_simp; linarith only [big,a,b,c]

theorem Rect.box (g : Rect r z) (big : 40000 ≤ r) (e : step p q) (flip far : Bool)
    (o : V2) :
    dist (Fabric.image e flip far o r z) (o+realPt (p+q)) ≤ 9/40 := by
  obtain ⟨x,y⟩ := g.dims big
  let T := Fabric.view e flip far
  rw [show Fabric.image e flip far o r z =
      Lock.place T.u T.v (Fabric.factor r*z.1,1/8+Fabric.factor r*z.2) + (o+realPt (p+q)) by
    ext <;> simp [Fabric.image,Fabric.center,Fabric.tip,T,Fabric.view,embed,Lock.place] <;> ring,
    dist_add_self_left]
  simpa [dist_zero_right] using axis_bound e flip far x (y.trans (show (63:ℝ)/500 ≤ 9/40 by norm_num))

theorem tip (e : Rail u h Q) (b : Bool) :
    read u (Rail.tip e b) = Fabric.center (Rail.start e) (Rail.stop e) 0 b := by
  cases b
  · rw [show Rail.tip e false = Trunk.post u (Rail.start e) (Rail.stop e) by rfl,
      (Trunk.ends u _ _).1.read_eq h]
    simp [Fabric.center,Fabric.tip,Fabric.hand,Fabric.shaft,sub_eq_add_neg]
  rw [show Rail.tip e true = Trunk.post u (Rail.stop e) (Rail.start e) by rfl,
    (Trunk.ends u _ _).2.read_eq h]
  simp [Fabric.center,Fabric.tip,Fabric.hand,Fabric.shaft]

def view (sense : Sheet u h Q → Bool) (L : ℚ) (e : Rail u h Q) (b : Bool) :=
  chart sense L (Regular.edge e) (Regular.active e) (Rail.tip e b)

theorem sides (sense : Sheet u h Q → Bool) (L : ℚ) (e : Rail u h Q) (b : Bool) :
    view sense L e b = Fabric.image (Rail.adj e) (sense (Regular.edge e)) b 0 L := by
  unfold view chart
  rw [Regular.axes,tip]
  rfl

def mid (e : Rail u h Q) := realPt (Rail.start e + Rail.stop e)

theorem view_bound (big : 40000 ≤ L) (g : Rect L z) :
    dist (view sense L e b z) (mid e) ≤ 9/40 := by
  rw [sides]
  unfold mid
  simpa only [zero_add] using g.box (by exact_mod_cast big) (Rail.adj e)
    (sense (Regular.edge e)) b 0

theorem member (e : Rail u h Q) (b : Bool) :
    Rail.tip e b ∈ ((route u h Q).board.corners (Regular.edge e)).take 2 := by
  change Rail.tip e b ∈ (Wire.points u h Q (.inl (Rail.face e))).take 2
  rw [Rail.stock]
  cases b <;> simp [Rail.tip,Trunk.link]

def main (sense : Sheet u h Q → Bool) (L : ℚ) (e : Rail u h Q) :=
  link ((Fabric.connectors h Q).part (Regular.edge e) (Regular.active e))
    (sense (Regular.edge e)) L

theorem end_eq (sense : Sheet u h Q → Bool) (big : 40000 ≤ L) (e : Rail u h Q) (b : Bool) :
    main sense L e = view sense L e b '' Ten.Opening.center L :=
  port _ _ big h (member e b)

theorem link_box (big : 40000 ≤ L) : Box (mid e) (9/40) (main sense L e) := by
  rw [end_eq sense big e false]
  rintro _ ⟨z,g,rfl⟩
  exact view_bound big (hub_rect (by exact_mod_cast big) z g)

end VertexDecision.Universal.Awning

