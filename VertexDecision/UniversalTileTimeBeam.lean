import VertexDecision.UniversalTileTimeLeads

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.TileTime
open Flare Trace Trace.Build Tilt Fabric Distance
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Regular (simple Arrives socket other reaches cell edge)
open Wire (Sheet route)
open Printer
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

variable {A B : Type} {w : A → Word} {v : B → Word} {u : A → ℤ}
  {h : ∀ i, 0 < u i} {n m : A → ℕ} {Q : ∀ i, Fin (m i) → Equation (Fin (n i))}
  {z : ∀ i, Distance.Block (Q i)} {e : ∀ i, Rail (u i) (h i) (Q i)}

section
variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u} {L : ℚ}

theorem twice (a : Sheet u h Q → Bool) : sense (sense a) = sense a := by
  have eq (e : Rail u h Q) (b : Bool) : set e (set e b) = set e b := by
    unfold set
    split_ifs <;> rfl
  funext i
  rcases i with ((g|r)|⟨t,_|_⟩|l)|j <;> first | rfl | exact eq _ _

theorem preset_eq : sense (preset (Q:=Q) (h:=h)) = Beam.finalSense :=
  twice raw

def stations (h : 0 < u) (Q : Fin m → Equation (Fin n)) (large : 10^9 ≤ u) (big : 40000 ≤ L) :
    Stations L (preset (h:=h) (Q:=Q)) where
  rest j e := (Beam.partAt large big j e).val
  fit j e := (Beam.partAt large big j e).property

theorem faceBeam (large : 10^9 ≤ u) (big : 40000 ≤ L) (k : Sheet u h Q)
    (e : Decor.active k = false) : face big (stations h Q large big) k e =
      (Beam.choose large big k e).val := by
  rcases k with ((g|l)|⟨y,_|_⟩|w)|j
  · change tile (sense preset) big (.inl g) = tile Beam.finalSense big (.inl g)
    rw [preset_eq]
  · contradiction
  · contradiction
  · change tile (sense preset) big (.inr y) = tile Beam.finalSense big (.inr y)
    rw [preset_eq]
  · contradiction
  rfl

theorem panelBeam (h : 0 < u) (Q : Fin m → Equation (Fin n)) (large : 10^9 ≤ u)
    (big : 40000 ≤ L) :
    panel big (stations h Q large big) = Beam.panel h Q large big := by
  have ext (x y : Regular.Panel h Q L) (a : x.sense = y.sense) (b : x.rest = y.rest) : x = y := by
    cases x
    cases y
    congr
  exact ext _ _ preset_eq (funext fun k => funext fun e => faceBeam large big k e)

end

open VertexDecision.Universal.Lattice.Time.SourceTable (pos scale grid big)

def loaded (x : Word) : Scene x → Bool := preset
def configured (x : Word) := stations (pos x) (grid x).equations (big x) (ample x)

theorem loadedT : Stamp.Bits id (roles loaded) := by
  apply sourceT (a:=fun _ => raw)
  apply writeRoles
  intro B v j y _ q
  exact rawT (i:=y) q

theorem configured_eq (x : Word) : output x (configured x) = Manufacture.print x := by
  unfold output configured Manufacture.print Manufacture.table
  rw [panelBeam]

end VertexDecision.Universal.TileTime
