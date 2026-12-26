import VertexDecision.UniversalCompactSenseLength
import VertexDecision.UniversalWideProfiles

noncomputable section
namespace VertexDecision.Universal.Fabric.Wide
open Flare Trace Build Ten Ten.World Tilt
open VertexDecision.Universal.Lattice (read unit)
open Decor (Weld Rims Sound main anchor)
open VertexDecision.Array (Equation)
open Printer (PrintOrder)
open Wire (Sheet route)
open scoped Classical
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {sense : Sheet u h Q → Bool} (big : 40000 ≤ L)
    (s : TileTime.Stations L sense)

variable (p : PrintOrder (route u h Q).board)

variable (a : Sound p.data.D) (t : p.data.D.graph.Tree) (c : Exclusive.Clear p.data.D.pins)
    {f : Weld p.data.D → Bool}
    (mode : ∀ w, Decor.rankedRole p Decor.active (Decor.main f w false) = true ∧
      Decor.rankedRole p Decor.active (Decor.main f w true) = false)

theorem part_bound (ok : TileTime.Compatible sense) (i : Sheet u h Q) :
    (part big s i).rim.length ≤ 12 := by
  by_cases z : Decor.active i = true
  · unfold part
    rw [(live (connectors h Q) h big sense (panel big s) i z).1,
        Packet.points,List.length_map,Fabric.size]
    decide
  have e := Bool.eq_false_iff.mpr z
  simp only [part,sheet,dite_eq_right z]
  change (Prong.face big s i e).rim.length ≤ 12
  rcases i with ((g|r)|⟨t,_|_⟩|l)|j
  · exact Compact.twelve ok (.inl g) (1/(10*(L:ℝ)))
  · contradiction
  · contradiction
  · exact Compact.twelve ok (.inr t) (1/(10*(L:ℝ)))
  · contradiction
  exact (s.rest j e).bound.trans (by decide)

theorem bound (ok : TileTime.Compatible sense) (j : Fin p.data.n) :
    ((base big s p a t c mode).rim j).length ≤ 12 := by
  change (numbered big s p j).rim.length ≤ 12
  rw [(match_part big s p j).1]
  exact part_bound big s ok _

variable (g : Profiles s)

theorem shape : (menu big s g).shape p a (base big s p a t c mode) := by
  refine ⟨funext fun j => (match_part big s p j).1,funext fun j => ?_,fun _ => ?_⟩
  · exact congrArg (fun v => atCorner v (unit u)⁻¹) (match_part big s p j).2
  rfl

theorem realize (o : Fin p.data.n) (d : ℕ)
    (match_pin : (menu big s g).attached)
    {root : Sheet u h Q} (go : (menu big s g).reached root)
    [Nonempty (Fin p.data.n)] :
    let A := (seat big s p a t c mode).full o t c big d
    ∃ (P : A.pins.Ancestry) (C : A.Flag → P2) (w : Decor.Face p.data.D d → ℝ),
      P.root = .inl (p.rank root) ∧ A.Scaled (real2 ∘ C) ∧ Cap.Pins.Prototype P C w :=
  (menu big s g).realize p a (seat big s p a t c mode) (shape big s p a t c mode g)
    match_pin (fun z => (mode z).1) go c o t big d (fun _ => rfl)

end VertexDecision.Universal.Fabric.Wide
