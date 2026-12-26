import VertexDecision.RimRelax

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline DiskSection Variants FrameRecover
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    {P : A.Ancestry} {C : R → Tilt.P2} {w : U → ℝ}
    {I J : Type} [Fintype I] {m : ℕ}

theorem StripCore.assembly (c : A.StripCore)
    (privateStart : ∀ k, A.pin k ≠ A.plates.start)
    (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ 10)
    (metric : A.congruent (Tilt.real2 ∘ C) (outlineFloor c.p)) :
    ∃ (b : Batch (UnitDisk A.WallIndex c.sel)) (g : UnitDisk A.WallIndex c.sel → Fin 3)
      (W : UnitDisk A.WallIndex c.sel → V3)
      (x : TrimV (Low (R:=R)) A.WallIndex A.Bottom c.sel → ETR.Point) (a : ℕ),
      let p := trimmed c.sel c.p b g W
      let y := ETR.spatial ∘ x
      let u := A.strip.trimUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g
      let j := A.strip.trimEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g
      let P : Instance := ⟨_,_,inferInstance,inferInstance,x,u,j⟩
      let e : U ↪ P.F := ⟨c.originalFace,c.original_inj⟩
      c.Scheduled c.allowance b ∧ Trim.Room b g W ∧
      0 < a ∧ y = Dilation.mul (a:ℝ) p ∧ P.plated 10 ∧
      Fintype.card P.F + Fintype.card P.N + 6141 = 17601 * Fintype.card R ∧
      P.preserves e ∧ (P.selection e ↔ A.Paper (Tilt.real2 ∘ C)) ∧
      (∃ (D : Direction u j) (d : Frame _ _), Faithful D d) ∧
      ∀ (E : Direction u j) frame, Faithful E frame →
        ∃ slots : ∀ i, A.strip.Requests A.sideLabel Parameters.tipIndex c.sel c.order c.which i →
            Trim.Index,
        (∀ i, Function.Injective (slots i) ∧ ∀ r,
          let k := slots i r
          b.sort i (Trim.orig (g i) k) = c.rimLabel i r ∧
            b.sort i (Trim.orig (g i) (Trim.next k)) = c.rimLabel i r) ∧
        ∀ (t : Ten.Reference I J) (m : ℕ), t.length ≤ m+3 →
          (A.Paper (Tilt.real2 ∘ C) → t.physical m) →
          (t.exact → ∃ z T v, StrictTree.Fit p u frame true T v ∅ z ∧
            Outline.Follows T ∧ c.UsesRims u z slots) →
          ∀ (D : Direction u j) d, Faithful D d → ∀ policy, Unfolds policy d y u ↔ t.exact := by
  obtain ⟨b,g,W,x,a,sched,tall,seats,h,pos,eq,sphere,sides,degree⟩ := c.integer27 10 plates
  have real : 0 < (a:ℝ) := by exact_mod_cast pos
  refine ⟨b,g,W,x,a,sched,h.room,pos,eq,⟨sphere,sides,degree,
    A.trim_sharp A.sideLabel c.sel c.order b.sort g c.ready.hits sphere degree⟩,A.trim_total c.sel,
    StripCore.preserved h tall privateStart real eq,
    (StripCore.base_iff (g:=g) real eq sphere.distinct metric).symm,
    OrdinaryPolicy.has_frame sphere,?_⟩
  intro E frame faith
  obtain ⟨f,assign,make⟩ := seats.sorted.relaxed faith (trim_realized h)
  refine ⟨f,assign,?_⟩
  intro t m enough read write
  apply (one_layout sphere real eq (yes:=t.exact)
    (fun dev conn => t.solve enough (read (trim_read metric h tall privateStart dev conn)))).2
  intro sol
  obtain ⟨z,T,v,l,w,r⟩ := write sol
  exact make z T v l w r

end
end VertexDecision.Cap.Pins
