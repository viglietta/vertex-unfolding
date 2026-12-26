import VertexDecision.TwinWall
import VertexDecision.PatternCost

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare
variable {s : Seeds} {n m k : ℕ} {a b c a' b' c' : V3} {z r depth z' r' depth' : ℝ} {p : Pattern}

theorem twinMix (u : Twin3 s n a a') (v : Twin3 s m b b') (q : Twin s k r r') :
    Twin3 s (n+m+2*k+2) (mix a b r) (mix a' b' r') :=
  ((u.smul ((Twin.one 0).sub q)).add (v.smul q)).mono (by omega)

theorem Pattern.twin (e : Profile.Cost n p) (w : p.rates = fun _ _ => 1)
    (u : Twin3 s n a a') (v : Twin3 s n b b') (x : Twin3 s n c c') (qz : Twin s n z z')
    (q : Twin s n r r') (d : Twin s n depth depth') (l : Bool) (i : Socket) :
    Twin3 s (48*n+30) ((p.build a b c z l).tip p.rates depth r i)
      ((p.build a' b' c' z' l).tip p.rates depth' r' i) := by
  let f := p.build a b c z l
  let f' := p.build a' b' c' z' l
  have D : Twin3 s (7*n+4) f.D f'.D := by
    have h := (twinMix (twinMix u v (.fixed e.side)) x (.fixed e.toward)).mono
      (show _ ≤ 7*n+4 by omega)
    exact ⟨h.1,h.2.1,qz.mono (by omega)⟩
  have U : Twin3 s (10*n+6) f.U f'.U := (twinMix D u (.fixed e.u)).mono (by omega)
  have V : Twin3 s (10*n+6) f.V f'.V := (twinMix D v (.fixed e.v)).mono (by omega)
  have w₁ : Twin s n (f.wDepth r) (f'.wDepth r') := by
    cases l
    · exact .fixed e.w
    exact q
  have z₁ : Twin s n (f.zDepth r) (f'.zDepth r') := by
    cases l
    · exact .fixed e.z
    exact q
  have W : Twin3 s (10*n+6) (f.W r) (f'.W r') := (twinMix D x w₁).mono (by omega)
  have raw (k : Knot) : Twin3 s (22*n+14) (f.raw r k) (f'.raw r' k) := by
    rcases k with j|j
    · rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
      · exact u.mono (by omega)
      · exact v.mono (by omega)
      exact x.mono (by omega)
    rcases (by decide : ∀ j : Row, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4) j with rfl|rfl|rfl|rfl|rfl
    · exact (twinMix W U (.fixed e.x)).mono (by omega)
    · exact U.mono (by omega)
    · exact (twinMix W x z₁).mono (by omega)
    · exact V.mono (by omega)
    exact (twinMix W V (.fixed e.y)).mono (by omega)
  rcases i with i|⟨m,i⟩
  · exact (raw (.inl i)).mono (by omega)
  have rate : Twin s n (f.clipRate r p.rates m i) (f'.clipRate r' p.rates m i) := by
    rw [w]
    simp only [Blueprint.clipRate,show f.mixed = l from rfl,show f'.mixed = l from rfl]
    split
    · exact q
    exact Twin.one _
  exact (twinMix (raw (.inr m)) (raw (ray m i)) (rate.mul d)).mono (by omega)

end VertexDecision.Cap.Patch
