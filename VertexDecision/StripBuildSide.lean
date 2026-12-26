import VertexDecision.StripBuildBase

noncomputable section
namespace VertexDecision.Cap

def Plates.faceLabel {U K B R : Type} (A : Plates U K B R) : A.Label :=
  ⟨(A.start,0),fun e => (by decide : (0:Fin 4) ≠ 2) (congrArg Prod.snd e)⟩

namespace Pins
open Flare WallLine Outline Filter _root_.Topology Parameters DiskSection
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1100000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3} {δ : ℝ → ℝ} {w : U → ℝ}

theorem UprightFamily.equip (up : A.UprightFamily X pos δ w) (B : ℝ)
    {j : A.Tile} {sel : Nonroot j → Fin 3} {G : Links A.Tile (Nonroot j)}
    (hit : A.plan.Hits G sel) (tree : G.Tree) :
    ∃ (d : ℝ) (order : Ordinary A.WallIndex sel → Bool)
      (p : CoreV (Low (R:=R)) A.WallIndex A.Bottom sel → V3)
      (M q t L : ℝ) (which : Ordinary A.WallIndex sel → Row → Bool → Bool)
      (rank : UnitDisk A.WallIndex sel → ℝ),
      ScalarQ d ∧ outlineFloor p = pos d ∧ A.Upright (X d) (pos d) (δ d) w ∧
      8*(B+4*L) ≤ t ∧
      A.plan.Parameters A.plates.special sel order A.foundation A.tile_count
        p tipIndex which G M q t (4*L) rationals rank := by
  obtain ⟨D,L,M,t,ε,ρ,z⟩ := tune up sel B
  obtain ⟨S,h,ν,depth,d,r,f,qh,qn,qp,qd,qr,all⟩ := z.rational hit tree
  obtain ⟨τ,C,deck⟩ := all.1.exists_deck
  obtain ⟨which,rank,_,params⟩ := all.1.install z deck f hit tree qh qn qp qd qr (all.2 τ C deck)
  exact ⟨d,S.order,_,M,_,t,L,which,rank,qd,rfl,all.1.upright,z.long,params⟩

end Pins
end VertexDecision.Cap

namespace VertexDecision.StripBuild
open Cap

set_option maxHeartbeats 5900000 in
run_cmd
  Lean.Elab.Command.liftCoreM <| build
    ((``Plates.special,``Plates.faceLabel) :: initial)
    [``Pins.UprightFamily.equip] `VertexDecision.StripSide

end VertexDecision.StripBuild
