import VertexDecision.UniversalSouthSide

noncomputable section
namespace VertexDecision.Universal.South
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
    {large : 10^9 ≤ u} {δ : ℝ} {M : Sheet u h Q → Motion}

open VertexDecision.Universal.Lattice (Address StationPart Parts LeadsOf endpiece blockAt read)
open TileTime (stations)
open Distance (Routed Bounded)
open Brace (Job)
open Printing (face pinAt Hook row)
open Ten.Opening (Allowed)
variable {a : Address Q} {Z : Lattice.Parts Q → Pose} {j : Job Q}

open Distance (Rail Block)
open Wire (Frame)
open Regular (cell)
variable {v : Distance.Block Q} {p : Pt} {r : Wire.Frame u h Q} {x : V2}

variable {p : PrintOrder (route u h Q).board}
    {z : Sound p.data.D} {t : p.data.D.graph.Tree}
    {c : Exclusive.Clear p.data.D.pins} {f : Weld p.data.D → Bool}
    {mode : ∀ w, Decor.rankedRole p Decor.active (main f w false) = true ∧
      Decor.rankedRole p Decor.active (main f w true) = false}
    {root : Fin p.data.n} [Nonempty (Fin p.data.n)]

local notation "B" => seat big S p z t c mode
local notation "I" => p.rank (start h Q)

omit [Nonempty (Fin p.data.n)] in
theorem launch : Side ((B).full root t c big d) (.inl I) (Imprint.bit B d) := by
  refine ⟨?_,rfl⟩
  change Ends (Fabric.Wide.numbered big S p I).rim
  rw [(Fabric.Wide.match_part big S p I).1,p.rank.symm_apply_apply]
  exact (list_ok big S).1

omit [Nonempty (Fin p.data.n)] in
theorem upper (other : ∀ i, i ≠ start h Q → High (face big S G i))
    (rows : ∀ i y (k : Hook i y) j l, l ≤ d+2 → High (row big S G d α i k.live y j l))
    (i : Decor.Face p.data.D d) (ne : i ≠ .inl I) :
    High (Imprint.patch B d α (G ∘ p.rank.symm) i) := by
  rcases i with i|⟨w,j,l⟩
  · rw [Imprint.patch,Printing.render]
    exact other _ (fun e => ne (congrArg Sum.inl (p.rank.symm_apply_eq.mp e)))
  rw [Imprint.patch,Printing.extras_eq]
  exact rows _ _ (Printing.hook z mode w) j l.val (by omega)

theorem show_side (main : Printing.Main big S D G) (aux : Printing.Outliers big S G d α)
    (frame : Canopy.Framed D big S G)
    (other : ∀ i, i ≠ start h Q → High (face big S G i))
    (rows : ∀ i y (k : Hook i y) j l, l ≤ d+2 → High (row big S G d α i k.live y j l))
    (ok : Allowed d L α δ) (sm : Bounded D (1/100))
    {C : ((B).full root t c big d).Flag → P2} (fit : ((B).full root t c big d).Scaled (real2 ∘ C)) :
    ∃ q, (((B).full root t c big d).pins.reorient (Imprint.bit B d)).Clean (real2 ∘ ((B).full root t c big d).pins.reprint (Imprint.bit B d) C) q ∧
      (launch (S:=S) (root:=root) (t:=t) (c:=c) (z:=z) (mode:=mode) (big:=big) (d:=d)).Ready q := by
  have prep := Imprint.setup (root:=root) (t:=t) (c:=c) (big:=big) (s:=B)
    (main.numbered (p:=p) (t:=t) (c:=c) (f:=f) mode) ok.toDecorated
    (aux.numbered (p:=p) (t:=t) (c:=c) (f:=f) mode) fit
  apply Side.open_side _ prep
  · change Drive.phaseAt h D (p.rank.symm I) = _
    rw [p.rank.symm_apply_apply,fixed]
  · change ∀ y, G (p.rank.symm I) y = G (p.rank.symm I) 0 + y
    rw [p.rank.symm_apply_apply]
    exact (pose frame sm).2
  · change (G (p.rank.symm I) 0).2 + 7/8 < _
    rw [p.rank.symm_apply_apply]
    exact (pose frame sm).1
  intro j ne
  rw [Imprint.marked]
  exact upper other rows j ne

end VertexDecision.Universal.South
