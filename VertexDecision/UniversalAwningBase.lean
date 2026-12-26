import VertexDecision.UniversalRegularAll
import VertexDecision.UniversalBraceAll
import VertexDecision.UniversalOpenJoint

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

abbrev Tile (i : Sheet u h Q) := Fabric.Outline (route u h Q).board u i

def RoofAt (sense : Sheet u h Q → Bool) (L : ℚ) (i : Sheet u h Q) (S : Tile i) :=
  ∀ k x, Regular.paired i k x → ∀ z : Decor.active k = true,
    Roof L (embed (((Fabric.connectors h Q).part k z).axes (sense k) x)
      (atCorner S.origin (unit u)⁻¹ x) (Fabric.factor L) ⁻¹' Lock.Plate.corners S.rim)

def corners {F : Type} {D : Board F} {i : F} (S : Fabric.Outline D u i) : Set V2 :=
  (fun z => z-S.origin) '' Lock.Plate.corners S.rim

def chart (sense : Sheet u h Q → Bool) (L : ℚ) (k : Sheet u h Q)
    (a : Decor.active k = true) (x : XY) :=
  embed (((Fabric.connectors h Q).part k a).axes (sense k) x)
    (read u x) (Fabric.factor L)

theorem normalized (sense : Sheet u h Q → Bool) (L : ℚ) (k : Sheet u h Q)
    (a : Decor.active k = true) (x : XY) (S : Tile i) :
    chart sense L k a x ⁻¹' corners S =
      embed (((Fabric.connectors h Q).part k a).axes (sense k) x)
      (atCorner S.origin (unit u)⁻¹ x) (Fabric.factor L) ⁻¹' Lock.Plate.corners S.rim := by
  ext w
  simp only [Set.mem_preimage,corners,Set.mem_image]
  have eq : chart sense L k a x w + S.origin =
      embed (((Fabric.connectors h Q).part k a).axes (sense k) x)
        (atCorner S.origin (unit u)⁻¹ x) (Fabric.factor L) w := by
    simp only [chart,embed,atCorner,Lattice.read]; abel
  simp only [sub_eq_iff_eq_add,eq,exists_eq_right]

theorem RoofAt.localize {sense : Sheet u h Q → Bool} {S : Tile i}
    (r : RoofAt sense L i S) (p : Regular.paired i k x) (a : Decor.active k = true) :
    Roof L (chart sense L k a x ⁻¹' corners S) := by
  rw [normalized]
  exact r _ _ p a

theorem regular (big : 40000 ≤ L) (sense : Sheet u h Q → Bool) (s : Regular.simple h v) :
    RoofAt sense L (Regular.cell h v)
      (Regular.install h v (Regular.mask sense v) (Regular.few sense s)
        (by exact_mod_cast big : 40000 ≤ (L:ℝ))) := by
  intro k x g a
  obtain ⟨e,f,eq,rfl,rfl⟩ := Regular.pair g
  obtain ⟨i,w⟩ := Regular.direction (Regular.adjacent e f)
  have r := Regular.use_side sense (v:=v) (e:=e) (i:=i) (f:=f) ⟨eq,w⟩
  have c : atCorner (Regular.offset (Block.cell v)) (unit u)⁻¹ (Rail.tip e f) =
      Regular.contact i := by
    rw [Regular.lines _ _ _ eq,eq]
    exact Regular.contact_eq h w
  change Roof L (embed (((Fabric.connectors h Q).part (Regular.edge e) (Regular.active e)).axes
    (sense (Regular.edge e)) (Rail.tip e f))
      (atCorner (Regular.offset (Block.cell v)) (unit u)⁻¹ (Rail.tip e f)) (Fabric.factor L) ⁻¹'
        Regular.outline (1/(10*(L:ℝ))) (Regular.mask sense v))
  rw [Regular.setting _ _ _ w,c]
  exact Regular.clear (by exact_mod_cast big) r

theorem fork (big : 40000 ≤ L) {sense : Sheet u h Q → Bool} (ok : Regular.Agrees sense)
    (t : Bough.Mark v) : RoofAt sense L (Regular.cell h v) (Regular.fork h v big) := by
  intro k x g a
  obtain ⟨e,f,eq,rfl,rfl⟩ := Regular.pair g
  obtain ⟨j,p,z⟩ := ok v t e f eq
  let T := Bough.pose h v
  change Roof L (embed (((Fabric.connectors h Q).part (Regular.edge e) (Regular.active e)).axes
    (sense (Regular.edge e)) (Rail.tip e f))
      (atCorner (Fabric.Tines.shift T (Block.cell v)) (unit u)⁻¹ (Rail.tip e f)) (Fabric.factor L) ⁻¹'
        Lock.Plate.corners (Fabric.Tines.outline T L))
  rw [Regular.axes,z,Regular.lines _ _ _ eq,Fabric.Tines.post T (L:ℝ) h p,Fabric.Tines.corners]
  exact Fabric.Tines.roof T (by exact_mod_cast big : 40000 ≤ (L:ℝ)) j

end VertexDecision.Universal.Awning

