import VertexDecision.UniversalPrinting

noncomputable section
namespace VertexDecision.Universal.Printing
open Flare Trace Trace.Build Tilt Branches UniversalWrite
open VertexDecision.Array (Equation)
open Wire (Sheet route)
open VertexDecision.Universal.Lattice (rate)
open Decor (Sound Weld main anchor)
open Printer (PrintOrder)
open Fabric.Wide (part origin base seat)
open Ten.World (Pose)
open scoped Classical
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {sense : Sheet u h Q → Bool} {big : 40000 ≤ L}
    {S : TileTime.Stations L sense} {d : ℕ} {α : ℕ → Turn}
    {D : Design Q (rate u)} {G : Sheet u h Q → V2 → V2}
    {p : PrintOrder (route u h Q).board}
    {a : Sound p.data.D} {t : p.data.D.graph.Tree}
    {c : Exclusive.Clear p.data.D.pins} {f : Weld p.data.D → Bool}
    {mode : ∀ w, Decor.rankedRole p Decor.active (main f w false) = true ∧
      Decor.rankedRole p Decor.active (main f w true) = false}

theorem Main.numbered (m : Main big S D G)
    (mode : ∀ w, Decor.rankedRole p Decor.active (main f w false) = true ∧
      Decor.rankedRole p Decor.active (main f w true) = false) :
    Imprint.Base (base big S p a t c mode) (G ∘ p.rank.symm) (Drive.phaseAt h D ∘ p.rank.symm) := by
  refine ⟨fun i => m.rigid (p.rank.symm i),fun i => m.direct (p.rank.symm i),?_,?_,?_,?_⟩
  · intro q e
    rw [corner,corner]
    exact m.pin _ (inverse p q e)
  · intro q e
    rw [render,render,Imprint.baseAt,corner]
    exact m.joined _ (inverse p q e)
  · intro q e
    rw [Imprint.baseAt,corner]
    exact m.plug.all _ (inverse p q e)
  intro i j ne gap
  rw [render,render]
  exact m.clear _ _ (p.rank.symm.injective.ne ne) (fun k => gap (link p i j k))

def row (big : 40000 ≤ L) (S : TileTime.Stations L sense) (G : Sheet u h Q → V2 → V2)
    (d : ℕ) (α : ℕ → Turn) (i : Sheet u h Q) (e : Decor.active i = true)
    (x : XY) (j : Bool) (k : ℕ) :=
  G i '' (embed (((Fabric.connectors h Q).part i e).axes (sense i) x) (origin big S i x)
      (Fabric.factor L) '' Ten.Opening.copy d L α false j k)

theorem extras_eq (w : Weld p.data.D) (j : Bool) (k : ℕ) :
    Imprint.extras (seat big S p a t c mode) d α (G ∘ p.rank.symm) w j k =
      row big S G d α _ (mode w).1 (anchor a w) j k := by
  simp only [Imprint.extras,Imprint.localMap,row]
  change G (p.rank.symm (main f w false)) ''
    (embed _ ((base big S p a t c mode).old (main f w false) (anchor a w)) _ '' _) = _
  rw [corner]
  rfl

end VertexDecision.Universal.Printing
