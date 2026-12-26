import VertexDecision.UniversalSweepPaths
import VertexDecision.UniversalSpliceSeats

noncomputable section
namespace VertexDecision.Universal.Travel.Drawing
open Flare Tilt Cap Relation Decor
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option Elab.async false

variable {F : Type} [Fintype F] {D : Board F} {flip : Weld D → Bool}
    {c : Base flip} {L : ℚ}
    (s : Drawing c L) (o : F) (a : Sound D) (t : D.graph.Tree)
    (big : 40000 ≤ L) (d : ℕ) (scale : Face D d → ℝ)

theorem budgets : (kit o a t c big d scale).Budgets (s.width d) (s.limit d) := by
  constructor
  · rintro (i | i)
    · exact s.own i
    exact fun _ _ => le_rfl
  · rintro (k|⟨z,j,i⟩)
    · exact s.left k
    change Stock.RowAxis.width L ≤
      s.width d (copy flip z (Stock.node d j (i.val+1)))
    unfold Stock.node
    split
    · exact le_rfl
    exact s.back z
  rintro (k|⟨z,j,i⟩)
  · exact s.right k
  change s.limit d (copy flip z (Stock.node d j (i.val+1)))
    (joint L c.point (.inr (.inr (z,j,i)) : End D d)) ≤ Stock.RowAxis.width L
  unfold Stock.node
  split
  · exact le_rfl
  rename_i h
  have e : i = last d := Fin.ext (by simp only [last]; omega)
  rw [joint,ite_eq_left e]
  exact s.socket z j

theorem assemble [Nonempty F] {root : F} (reach : s.Reached root)
    (mainScale : ∀ i, scale (.inl i) = 1)
    (rowScale : ∀ p, scale (.inr p) = Fabric.factor L ^ 2) :
    let A := kit o a t c big d scale
    ∃ P : A.pins.Ancestry, P.root = .inl root ∧ A.Scaled (real2 ∘ A.place (s.image d)) ∧
      Pins.Prototype P (A.place (s.image d)) (s.width d) := by
  apply Travel.prototype _ _ _ (s.all big reach) _ _ (s.budgets o a t big d scale)
  rintro (i | ⟨z,j,i⟩)
  · change PatternFit (c.rim i) (scale (.inl i)) (s.w i) (s.b i) (s.f i)
    rw [mainScale]
    exact s.fit i
  change PatternFit (Stock.rim L d (.inr (j,i))) (scale (.inr (z,j,i))) _ _ _
  rw [rowScale]
  exact (Stock.RowAxis.row big j i).1

end VertexDecision.Universal.Travel.Drawing
