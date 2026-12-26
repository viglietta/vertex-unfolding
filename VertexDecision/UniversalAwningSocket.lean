import VertexDecision.UniversalAwningRack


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


variable {xs : List XY} {P : Fabric.Packet u xs} {flip : Bool} {y : XY}

def axle (P : Fabric.Packet u xs) := read u P.move + realPt (P.p+P.q)

theorem port_at (P : Fabric.Packet u xs) (flip : Bool) (big : 40000 ≤ L)
    (h : 0 < u) (z : x ∈ xs.take 2) :
    joint P flip L x = Fabric.image P.edge flip (P.far x) (read u P.move) L := by
  have p := P.port_eq flip h big z
  change Fabric.offset P.p P.q - read u P.move + read u x =
    Fabric.offset P.p P.q + Fabric.tip P.p P.q (P.far x) at p
  have g : read u x = Fabric.center P.p P.q (read u P.move) (P.far x) := by
    apply add_left_cancel (a:=Fabric.offset P.p P.q - read u P.move)
    rw [p,Fabric.center]
    abel
  unfold joint
  rw [g]
  rfl

theorem packet_bound (big : 40000 ≤ L) (h : 0 < u) (z : x ∈ xs.take 2) :
    Box (axle P) (9/40) (link P flip L) := by
  rw [port P flip big h z,port_at P flip big h z]
  rintro _ ⟨w,k,rfl⟩
  have e : 40000 ≤ (L:ℝ) := by exact_mod_cast big
  exact (hub_rect e w k).box e _ _ _ _

theorem row_bound (ok : Decorated d L a) (len : Short d L) (h : 0 < u)
    (z : x ∈ xs.take 2) (m : l ≤ d+2) :
    Box (axle P) (9/40) (joint P flip L x '' copy d L a b j l) := by
  rw [port_at P flip (by exact_mod_cast ok.big : 40000 ≤ L) h z]
  rintro _ ⟨w,k,rfl⟩
  exact (row_rect ok len m w k).box ok.big _ _ _ _

theorem row_eq (big : 40000 ≤ L) (h : 0 < u) (z : x ∈ xs.take 2) (w : y ∈ xs.take 2) :
    joint P flip L x '' copy d L a b j l =
      joint P flip L y '' copy d L a (P.far y ^^ P.far x ^^ b) j l := by
  rw [port_at P flip big h z,port_at P flip big h w,copy,copy,
    Set.image_image,Set.image_image]
  congr 1
  funext r
  cases P.far x <;> cases P.far y <;> cases b <;>
    simp [Ten.Opening.side,Ten.Opening.reflect,
      Fabric.mirror _ _ _ (by exact_mod_cast big : 40000 ≤ (L:ℝ))]

theorem RoofAt.other {S : Tile i} (r : RoofAt sense L i S) (p : Regular.paired i k x)
    (t : Decor.active k = true) (ok : Allowed d L a δ)
    (w : y ∈ ((route u h Q).board.corners k).take 2) (m : l ≤ d+2) :
    Disjoint (convexHull ℝ (chart sense L k t y '' copy d L a b j l))
      (convexHull ℝ (corners S)) := by
  change Disjoint (convexHull ℝ (joint ((Fabric.connectors h Q).part k t) (sense k) L y ''
    copy d L a b j l)) _
  rw [row_eq (by exact_mod_cast ok.big) h w (primary p t)]
  exact r.avoids p t ok _ _ _ m

end VertexDecision.Universal.Awning

