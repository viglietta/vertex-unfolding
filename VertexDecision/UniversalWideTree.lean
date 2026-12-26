import VertexDecision.UniversalWideWorks
import VertexDecision.UniversalWideBlock
import VertexDecision.UniversalWideSpace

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

open Travel (Broad Profile)
open Regular (cell)
variable {v : Distance.Block Q}

open Relation Travel
open VertexDecision.Universal.Lattice (Parts LeadsOf Address owner endpiece)
open Wire (Frame)
variable (g : Profiles s)

open VertexDecision.Universal.Lattice (StationPart address blockAt insertAt Member)

namespace Works
variable {big s g}

theorem arrive (a : Works big s g) (l : LeadsOf u h Q) :
    EdgePath big s g (central h Q (.main 0 0)) (.inr (endpiece l)) :=
  (all_frames big s g a.cross (Wire.tail l)).tail
    ⟨_,terminal l,.inl ⟨rfl,rfl,(a.ports l).2⟩⟩

theorem reached (a : Works big s g) :
    (menu big s g).reached (central h Q (.main 0 0)) := by
  rintro (i | ⟨p,i⟩)
  · exact all_frames big s g a.cross i
  have f : (blockAt u h p).filled := Lattice.filled _ _ _ _ _
  apply f (fun j => EdgePath big s g (central h Q (.main 0 0)) (atJob h p j)) _ _ _ i
  · intro j e
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp e
    exact a.arrive ⟨p,.inl k⟩
  · intro j e
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp e
    exact a.arrive ⟨p,.inr k⟩
  exact fun k e j => j.tail (a.step e)

end Works

variable (p : PrintOrder (route u h Q).board)

variable (a : Sound p.data.D) (t : p.data.D.graph.Tree) (c : Exclusive.Clear p.data.D.pins)
    {f : Weld p.data.D → Bool}
    (mode : ∀ w, Decor.rankedRole p Decor.active (Decor.main f w false) = true ∧
      Decor.rankedRole p Decor.active (Decor.main f w true) = false)

theorem ready (o : Fin p.data.n) (d : ℕ) (ok : Works big s g) [Nonempty (Fin p.data.n)] :
    let A := (seat big s p a t c mode).full o t c big d
    ∃ (P : A.pins.Ancestry) (C : A.Flag → P2) (w : Decor.Face p.data.D d → ℝ),
      A.Scaled (real2 ∘ C) ∧ Cap.Pins.Prototype P C w := by
  obtain ⟨P,C,w,_,r,b⟩ :=
    realize big s p a t c mode g o d ok.budgets ok.reached
  exact ⟨P,C,w,r,b⟩

end VertexDecision.Universal.Fabric.Wide
