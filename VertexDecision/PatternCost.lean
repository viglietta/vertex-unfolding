import VertexDecision.HubCost
import VertexDecision.WallCost

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare
variable {n m k : ℕ} {a b c : V3} {z r depth : ℝ} {p : Pattern}

theorem mix_cost (u : SmallRat3 n a) (v : SmallRat3 m b) (q : SmallRat k r) :
    SmallRat3 (n+m+2*k+2) (mix a b r) :=
  ((u.smul ((SmallRat.one 0).sub q)).add (v.smul q)).mono (by omega)

theorem Pattern.cost (e : Profile.Cost n p) (w : p.rates = fun _ _ => 1)
    (u : SmallRat3 n a) (v : SmallRat3 n b) (x : SmallRat3 n c) (qz : SmallRat n z)
    (q : SmallRat n r) (d : SmallRat n depth) (b' : Bool) (m : Row) (i : Fin 3) :
    SmallRat3 (48*n+30) ((p.build a b c z b').rim p.rates depth r m i) := by
  let f := p.build a b c z b'
  have D : SmallRat3 (7*n+4) f.D := by
    have h := (mix_cost (mix_cost u v e.side) x e.toward).mono (show _ ≤ 7*n+4 by omega)
    exact ⟨h.1,h.2.1,qz.mono (by omega)⟩
  have U : SmallRat3 (10*n+6) f.U := (mix_cost D u e.u).mono (by omega)
  have V : SmallRat3 (10*n+6) f.V := (mix_cost D v e.v).mono (by omega)
  have w₁ : SmallRat n (f.wDepth r) := by unfold Blueprint.wDepth;split;exact q;exact e.w
  have z₁ : SmallRat n (f.zDepth r) := by unfold Blueprint.zDepth;split;exact q;exact e.z
  have W : SmallRat3 (10*n+6) (f.W r) := (mix_cost D x w₁).mono (by omega)
  have raw (k : Knot) : SmallRat3 (22*n+14) (f.raw r k) := by
    rcases k with j|j
    · rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
      · exact u.mono (by omega)
      · exact v.mono (by omega)
      exact x.mono (by omega)
    rcases (by decide : ∀ j : Row, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4) j with rfl|rfl|rfl|rfl|rfl
    · exact (mix_cost W U e.x).mono (by omega)
    · exact U.mono (by omega)
    · exact (mix_cost W x z₁).mono (by omega)
    · exact V.mono (by omega)
    exact (mix_cost W V e.y).mono (by omega)
  have rate : SmallRat n (f.clipRate r p.rates m i) := by
    rw [w]
    unfold Blueprint.clipRate
    split
    · exact q
    exact SmallRat.one _
  exact (mix_cost (raw (.inr m)) (raw (ray m i)) (rate.mul d)).mono (by omega)

end VertexDecision.Cap.Patch
