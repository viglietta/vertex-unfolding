import VertexDecision.UniversalGarageRows
import VertexDecision.UniversalPrintingRows

noncomputable section
namespace VertexDecision.Universal.Garage
open Flare Trace.Build UniversalWrite
open Trace (Slot focus)
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read unit rate LeadsOf endpiece)
open Brace (Job)
open Bar (Node)
open SocketBlock (Piece)
open Wire (Sheet route)
open Distance (Box Bounded near_iff)
open Ten.Opening (Allowed)
open Ten.World (Pose)
open Branches (Turn)
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {up b f k : Bool} {D : Design Q (rate u)} {j : Job Q} {L : ℚ}
    {large : 10^9 ≤ u} {big : 40000 ≤ L} {i r : Node} {x y c : V2}
    {A B : Set V2} {a : ℕ → Turn} {N w : ℕ} {δ : ℝ}

open Measure (Part addAt startAt liftAt piece rims common)
open Lock.Plate (hand)
variable {p q : Piece}

open TileTime (stations preset)
open Fabric.Wide (part origin)
open PhysicalHinge (shift shift_view Direct turn)
variable {v : Turn}


open Printing (Hook)
variable {H : Sheet u h Q → V2 → V2} {s t : XY} {l : ℕ}

theorem row_map (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (v : Turn) (up : Bool) (i : Node)
    (e : Decor.short i = true) (s : XY)
    (g : H (j.tile h up i) = (pose h large big D j v (.rack up i)).view)
    (N : ℕ) (a : ℕ → Turn) (b : Bool) (w : ℕ) :
    Printing.row big (stations h Q large big) H N a (j.tile h up i) e s b w =
      strip h L D j up i e s N a b w := by
  unfold Printing.row
  rw [g,strip,addAt,Set.image_image,Set.image_image]
  apply Set.image_congr
  intro x _
  rw [pose,shift_view]
  have eq : preset (j.tile h up i) = Beam.finalSense (j.tile h up i) := rfl
  simp only [Awning.chart,eq,origin,embed,atCorner,Lattice.read]
  abel

theorem slot (s' : Hook (j.tile h up i) s) : SlotAt h j up i s := by
  obtain ⟨_,_,z⟩ := s'.pair
  exact Awning.primary z s'.live

theorem hook_spine (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (v : Turn) (p : Piece)
    (c : Hook (j.pack h p) s) (g : H (j.pack h p) = (pose h large big D j v p).view)
    (N : ℕ) (a : ℕ → Turn) (b : Bool) :
    Printing.row big (stations h Q large big) H N a (j.pack h p) c.live s b (N+3) =
      Printing.face big (stations h Q large big) H (j.pack h p) := by
  have k := c.live
  cases p with
  | rack up i =>
    rw [Printing.face,g]
    erw [row_map h large big D j v up i c.live s g]
    exact strip_end large big D j v up c.live (slot (i:=i) c) N a b
  | _ => contradiction

theorem hook_row (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (v : Turn) (p : Piece)
    (c : Hook (j.pack h p) s) (g : H (j.pack h p) = (pose h large big D j v p).view)
    (ok : Allowed N L a δ) (len : Awning.Short N L) (b : Bool) (hw : w ≤ N+2) :
    ∃ up i, p = .rack up i ∧
      Rack h large big D j up i false
        (Printing.row big (stations h Q large big) H N a (j.pack h p) c.live s b w) := by
  have k := c.live
  cases p with
  | rack up i =>
    refine ⟨up,i,rfl,?_⟩
    erw [row_map h large big D j v up i c.live s g]
    exact strip_rack large big D j up k (slot (i:=i) c) ok len b hw
  | _ => contradiction

theorem hook_window (large : 10^9 ≤ u) (big : 40000 ≤ L) (sm : Bounded D (1/100))
    (j : Job Q) (v : Turn) (p : Piece)
    (c : Hook (j.pack h p) s) (g : H (j.pack h p) = (pose h large big D j v p).view)
    (ok : Allowed N L a δ) (len : Awning.Short N L) (b : Bool) (hw : w ≤ N+2) :
    District.Window D h large big ⟨j.name,p⟩
      (Printing.row big (stations h Q large big) H N a (j.pack h p) c.live s b w) := by
  obtain ⟨up,i,rfl,f⟩ := hook_row large big D j v p c g ok len b hw
  exact f.window sm

theorem hook_far (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (e : v.act (Supply.Bank.input u j.long) = liftAt D j)
    (p : Piece) (c : Hook (j.pack h p) s)
    (g : H (j.pack h p) = (pose h large big D j v p).view)
    (ok : Allowed N L a δ) (len : Awning.Short N L) (b : Bool) (hw : w ≤ N+2)
    (d : H (j.pack h q) = (pose h large big D j v q).view) (ne : p ≠ q) :
    Disjoint (convexHull ℝ (Printing.row big (stations h Q large big) H N a (j.pack h p) c.live s b w))
      (convexHull ℝ (Printing.face big (stations h Q large big) H (j.pack h q))) := by
  obtain ⟨up,i,rfl,f⟩ := hook_row large big D j v p c g ok len b hw
  rw [Printing.face,d]
  exact f.apart (equipment h large big D j e q) ne

theorem hook_pair (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (v : Turn)
    (p q : Piece) (c : Hook (j.pack h p) s) (d : Hook (j.pack h q) t)
    (g : H (j.pack h p) = (pose h large big D j v p).view)
    (y : H (j.pack h q) = (pose h large big D j v q).view)
    (ne : (p,s) ≠ (q,t))
    (ok : Allowed N L a δ) (len : Awning.Short N L) (b f : Bool) (hw : w ≤ N+2) (hl : l ≤ N+2) :
    Disjoint (convexHull ℝ (Printing.row big (stations h Q large big) H N a (j.pack h p) c.live s b w))
      (convexHull ℝ (Printing.row big (stations h Q large big) H N a (j.pack h q) d.live t f l)) := by
  by_cases x : p = q
  · subst q
    obtain ⟨up,i,rfl,_⟩ := hook_row large big D j v p c g ok len b hw
    erw [row_map h large big D j v up i c.live s g,row_map h large big D j v up i d.live t y]
    exact different ok D c.live (slot (i:=i) c) (slot (i:=i) d)
      (fun e => ne (by rw [e])) hw hl b f
  obtain ⟨up,i,rfl,u⟩ := hook_row large big D j v p c g ok len b hw
  obtain ⟨side,r,rfl,z⟩ := hook_row large big D j v q d y ok len f hl
  exact u.apart (.rack z) x

end VertexDecision.Universal.Garage

