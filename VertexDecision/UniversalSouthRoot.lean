import VertexDecision.UniversalSouthRise

noncomputable section
namespace VertexDecision.Universal.Fabric.Wide
open Decor
open Flare Trace.Build Ten.World Tilt Branches
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option Elab.async false

open Cap.Pins FrameRecover Variants Printer
open Bloom.Search.Binary.Gen Complexity

attribute [local instance] closedInhab closedInhabPlates

open Trace
open VertexDecision.Array (Equation)

theorem path_from_south {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} (h : 0 < u) :
    (Wire.frame u h Q).joined (Distance.Block.face u h (South.bottom Q))
      (Wire.center u h Q (.main 0 0)) := by
  let v : VertexDecision.Array.Spine.Body (n+3*m) := .inl (0,0)
  change (Wire.frame u h Q).joined _ (.inl (Trunk.hubAt _ (node v)))
  rw [Trunk.hub_eq]
  apply (Wire.trunk u h Q).joined
  exact Trunk.joined u (Trunk.mouths Q) _

theorem southward {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u} {L : ℚ}
    {sense : Wire.Sheet u h Q → Bool} {big : 40000 ≤ L} {s : TileTime.Stations L sense}
    {g : Profiles s} (ok : Works big s g) :
    (menu big s g).reached (South.start h Q) := by
  intro i
  exact (across big s g (path_from_south h)).trans (ok.reached i)

theorem from_south (x : Word) :
    ∃ (P : (assembly x).pins.Ancestry) (C : (assembly x).Flag → P2) (w : Plates x → ℝ),
      P.root = southern x ∧ (assembly x).Scaled (real2 ∘ C) ∧ Prototype P C w := by
  let _ : Nonempty (Fin (sourceOrder x).data.n) := ⟨(Printer.reaches x).choose⟩
  have ok := allStations (Q:=(Lattice.Time.SourceTable.grid x).equations)
    (Lattice.Time.SourceTable.pos x) (Lattice.Time.SourceTable.big x) (ample x)
  exact realize (ample x) (TileTime.configured x) (sourceOrder x) (Decor.printed x) (Printer.tree x)
    (unique_slots x) (f:=select x) (selected x) _ (Printer.reaches x).choose
    (supply x).height ok.budgets (southward ok)

theorem prepared_space (x : Word) :
    ∃ (P : (upright x).Ancestry) (C : (assembly x).Flag → P2) (w : Plates x → ℝ),
      P.root = (upright x).owner (upright x).root ∧
      (assembly x).Scaled (real2 ∘ C) ∧
      Prototype P ((assembly x).pins.reprint (reverseAt x) C) w := by
  obtain ⟨P,C,w,f,fit,t⟩ := from_south x
  let A := (assembly x).pins
  let H := A.rerooted (reverseAt x) P
  have k := A.reprint_prototype (reverseAt x) t
  let p : (upright x).Ancestry :=
    ⟨H.root,H.depth,H.prev,H.entry,H.port,H.host,H.source,H.joint,H.before⟩
  exact ⟨p,C,w,f,fit,k.faces,k.incoming,k.width,k.span⟩

end VertexDecision.Universal.Fabric.Wide
