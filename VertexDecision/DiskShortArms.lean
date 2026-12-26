import VertexDecision.DiskShortGlobalIndexed
import VertexDecision.DiskExtract

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Global
open Flare DiskArms

variable {F D : Type} {M q B : ℝ} {walls : F → V3 → Prop}
    {rim : D → Fin 3 → V3} {rank : D → ℝ} {b : Batch D} {g : D → Fin 3} {W : D → V3}

variable (h : Global M q walls rim rank b g W)
include h

theorem contact {f : F} {d : D} {a : Panel} {p : V3}
    (w : walls f p) (onF : faces b g W walls (.inr (d,a)) p) :
    ∃ i, has (g d) a (base i) ∧ rim d (b.sort d i) = p := by
  obtain ⟨x,hit,rfl⟩ := (at_panel (b:=b) (g:=g) (W:=W) (walls:=walls) d a p).mp onF
  obtain ⟨i,rfl⟩ := h.base_only f d x w
  exact ⟨i,hit,(h.valid.at_base d i).symm⟩

theorem arms_at (frame : Frames walls rim) (bp : 0 < B)
    (small : ∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ B^2)
    {d : D} (far : 2*M*B ≤ b.t d) {f : F} {a : Panel} {p : V3}
    (w : walls f p) (onF : faces b g W walls (.inr (d,a)) p) :
    ∃ u v L, faces b g W walls (.inr (d,a)) u ∧ faces b g W walls (.inr (d,a)) v ∧
      0 < L ∧ 200*B ≤ theta M*L ∧ Arms (theta M) L (u-p) (v-p) := by
  obtain ⟨j,k,rfl⟩ := h.contact w onF
  rcases a with ⟨z,i⟩
  have e : z = false := k.1
  subst z
  let c := profile b g d
  have l : faces b g W walls (.inr (d,(false,i))) (c.point (b.t d) i) :=
    .inr (.inr (.inl rfl))
  have r : faces b g W walls (.inr (d,(false,i))) (c.point (b.t d) (next i)) :=
    .inr (.inr (.inr rfl))
  have near (u : Index) : Nearby (b.t d) (c.foot u) (rim d (b.sort d j)) :=
    h.valid.broad frame bp small far (c.idx u) _
  rw [← (h.valid.ready d).scale] at far ⊢
  rcases c.near (h.valid.ready d).valid i _ (near i) (near (next i)) with ⟨x,y⟩|⟨x,y⟩
  · exact ⟨_,_,_,l,r,end_test x y (b.chart d).big bp far⟩
  exact ⟨_,_,_,r,l,end_test x y (b.chart d).big bp far⟩

end VertexDecision.DiskSection.ShortBand.Global
