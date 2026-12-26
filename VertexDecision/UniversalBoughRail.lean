import VertexDecision.UniversalBoughGrid
import VertexDecision.UniversalRegularRail

noncomputable section
namespace VertexDecision.Universal.Bough
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Distance (Block Rail)
open VertexDecision.Universal.Wire (Site)
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v w : Distance.Block Q} {e : Rail u h Q} {p q : Pt}

open Regular (socket other adjacent)

theorem source (s : Site Q) (o : s.2.val = 0) :
    Wire.fromAt s = Trunk.place s.1.host := by
  change Wire.fromAt s = s.1.port.point 46
  simp only [Wire.fromAt,Wire.orig,o,ite_true,Wire.at_zero]

theorem destination (s : Site Q) (o : s.2.val = 0) :
    Wire.loc s = s.1.port.point 45 := by
  have a (r : RodKind) (b : Bool) : Wire.way r b 0 = (0,45) := by
    cases r <;> cases b <;> rfl
  rw [Wire.loc,o,a,Wire.at_zero]

theorem from_side (a : Block.cell v = Rail.start e) : Block.dirs u h v (Rail.stop e) := by
  rcases e with k|s|l
  · obtain rfl := Block.injective (show Block.cell v = Block.cell (.inl (trunk k) : Distance.Block Q) from a)
    exact (Trunk.directions (Trunk.mouths Q) k).1
  · by_cases z : s.2.val = 0
    · obtain rfl := Block.injective (show Block.cell v = Block.cell (.inl s.1.host : Distance.Block Q)
        from a.trans (source _ z))
      exact .inr ⟨s.1,rfl,destination _ z⟩
    obtain rfl := Block.injective (show Block.cell v = Block.cell (.inr (Wire.up s z) : Distance.Block Q)
      from a.trans (Wire.before _ z))
    exact .inr (.inl ⟨s,z,rfl,rfl⟩)
  obtain rfl := Block.injective (show Block.cell v = Block.cell (.inr (Wire.mouth l) : Distance.Block Q) from a)
  exact .inr (.inr ⟨l,rfl,rfl⟩)

theorem to_side (a : Block.cell v = Rail.stop e) : Block.dirs u h v (Rail.start e) := by
  rcases e with k|s|l
  · obtain rfl := Block.injective (show Block.cell v = Block.cell (.inl (crown k) : Distance.Block Q) from a)
    exact (Trunk.directions (Trunk.mouths Q) k).2
  · obtain rfl := Block.injective (show Block.cell v = Block.cell (.inr s : Distance.Block Q) from a)
    exact .inl rfl
  rcases v with g|t
  · exact (Outlet.off_grid (.inr l : Outlet.Joint u h Q) g a.symm).elim
  exact (Outlet.no_end t l a).elim

theorem used {f : Bool} (a : Block.cell v = socket e f) :
    step (Block.cell v) (other e f) ∧ Block.dirs u h v (other e f) := by
  refine ⟨by rw [a]; exact adjacent e f,?_⟩
  cases f
  · exact from_side (e:=e) a
  exact to_side (e:=e) a

theorem isolated (a : Block.cell v = Rail.start e) (b : Block.cell w = Rail.stop e)
    (i : Mark v) (j : Mark w) : False := by
  rcases e with k|s|l
  · obtain rfl := Block.injective (show Block.cell v = Block.cell (.inl (trunk k) : Distance.Block Q) from a)
    obtain rfl := Block.injective (show Block.cell w = Block.cell (.inl (crown k) : Distance.Block Q) from b)
    exact i ((opposite (Trunk.walk_one k)).mpr j)
  · obtain rfl := Block.injective (show Block.cell w = Block.cell (.inr s : Distance.Block Q) from b)
    by_cases z : s.2.val = 0
    · obtain rfl := Block.injective (show Block.cell v = Block.cell (.inl s.1.host : Distance.Block Q)
        from a.trans (source _ z))
      exact i s.1.port.even
    obtain rfl := Block.injective (show Block.cell v = Block.cell (.inr (Wire.up s z) : Distance.Block Q)
      from a.trans (Wire.before _ z))
    exact no_third_up j z i
  obtain rfl := Block.injective (show Block.cell v = Block.cell (.inr (Wire.mouth l) : Distance.Block Q) from a)
  exact end_thin l i

theorem independent (a : Block.cell v = Rail.start e) (b : Block.cell w = Rail.stop e) :
    Thin (Block.dirs u h v) ∨ Thin (Block.dirs u h w) := by
  by_cases i : Mark v
  · exact .inr (narrow h (isolated a b i))
  exact .inl (narrow h i)

theorem tail_free (l : Lattice.LeadsOf u h Q) :
    Thin (Block.dirs u h (.inr (Wire.mouth l) : Distance.Block Q)) :=
  narrow h (end_thin l)

end VertexDecision.Universal.Bough

