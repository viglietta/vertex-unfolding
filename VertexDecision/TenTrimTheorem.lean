import VertexDecision.DiskTrimSharp
import VertexDecision.DiskTrimRoom
import VertexDecision.DiskTrimPaths
import VertexDecision.RimAssembly
import VertexDecision.OrdinaryPolicy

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

theorem Prototype.twenty_seven (h : Prototype P C w)
    (privateStart : ∀ k, A.pin k ≠ A.plates.start)
    (n : ℕ) (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ n) (L : ℝ)
    {yes : Prop} (sound : A.Paper (Tilt.real2 ∘ C) → yes) :
    ∃ (c : A.StripCore) (b : Batch (UnitDisk A.WallIndex c.sel))
      (g : UnitDisk A.WallIndex c.sel → Fin 3) (W : UnitDisk A.WallIndex c.sel → V3)
      (x : TrimV (Low (R:=R)) A.WallIndex A.Bottom c.sel → ETR.Point) (a : ℕ),
      let p := trimmed c.sel c.p b g W
      let y := ETR.spatial ∘ x
      let u := A.strip.trimUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g
      let j := A.strip.trimEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g
      8*(L+4*c.L) ≤ c.t ∧ c.Scheduled c.allowance b ∧ c.SortedSeats b g ∧ Trim.Room b g W ∧
      0 < a ∧ y = Dilation.mul (a:ℝ) p ∧ PolyhedralSphere (FaceOn y u) y u j ∧
      (∀ f, Flags.mass (u f) ≤ max n 8) ∧ (∀ v, Flags.mass (j v) ≤ 27) ∧
      (∃ v, Flags.mass (j v) = 27) ∧
      (∀ x : Low (R:=R), Flags.mass (j (.inl (.inl (.inl x)))) ≤ 23) ∧
      (∀ i o, ∃ z, StrictTree.Metric (y ∘ Outline.trimPoint c.sel b.sort i) (Trim.has (g i)) z ∧
        StrictTree.Extreme (Trim.has (g i)) z ∧
        StrictTree.Exact (Trim.has (g i)) z (Trim.Profile.Path.tree o)) ∧
      (∃ (D : Direction u j) (d : Frame _ _), Faithful D d) ∧
      (∀ d : Development (FaceOn y u), d.connected → yes) ∧
      ((yes → JointLayout p u j) → ∀ (E : Direction u j) e, Faithful E e →
          ∀ policy, Unfolds policy e y u ↔ yes) := by
  obtain ⟨c,metric,large,_⟩ := h.strip_shell privateStart n plates L
  obtain ⟨b,g,W,x,a,sched,tall,seats,H,pos,eq,sphere,sides,degree⟩ := c.integer27 n plates
  refine ⟨c,b,g,W,x,a,large,sched,seats.sorted,H.room,pos,eq,sphere,sides,degree,
    A.trim_sharp A.sideLabel c.sel c.order b.sort g c.ready.hits sphere degree,
    A.trim_low A.sideLabel c.sel c.order b.sort g sphere,
    StripCore.local_paths H (a:=(a:ℝ)) (by exact_mod_cast pos) eq,
    OrdinaryPolicy.has_frame sphere,?_⟩
  apply one_layout sphere (r:=(a:ℝ)) (by exact_mod_cast pos) eq
  exact fun d conn => sound (StripCore.trim_read metric H tall privateStart d conn)

theorem Prototype.ten_twenty_seven (h : Prototype P C w)
    (privateStart : ∀ k, A.pin k ≠ A.plates.start)
    (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ 10)
    (L : ℝ) (t : Ten.Reference I J) (enough : t.length ≤ m+3)
    (extract : A.Paper (Tilt.real2 ∘ C) → t.physical m) :
    ∃ (c : A.StripCore) (b : Batch (UnitDisk A.WallIndex c.sel))
      (g : UnitDisk A.WallIndex c.sel → Fin 3) (W : UnitDisk A.WallIndex c.sel → V3)
      (x : TrimV (Low (R:=R)) A.WallIndex A.Bottom c.sel → ETR.Point) (a : ℕ),
      let p := trimmed c.sel c.p b g W
      let y := ETR.spatial ∘ x
      let u := A.strip.trimUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g
      let j := A.strip.trimEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g
      8*(L+4*c.L) ≤ c.t ∧ c.Scheduled c.allowance b ∧ c.SortedSeats b g ∧ Trim.Room b g W ∧
      0 < a ∧ y = Dilation.mul (a:ℝ) p ∧ PolyhedralSphere (FaceOn y u) y u j ∧
      (∀ f, Flags.mass (u f) ≤ 10) ∧ (∀ v, Flags.mass (j v) ≤ 27) ∧
      (∃ v, Flags.mass (j v) = 27) ∧
      (∀ x : Low (R:=R), Flags.mass (j (.inl (.inl (.inl x)))) ≤ 23) ∧
      (∀ i o, ∃ z, StrictTree.Metric (y ∘ Outline.trimPoint c.sel b.sort i) (Trim.has (g i)) z ∧
        StrictTree.Extreme (Trim.has (g i)) z ∧
        StrictTree.Exact (Trim.has (g i)) z (Trim.Profile.Path.tree o)) ∧
      (∃ (D : Direction u j) (d : Frame _ _), Faithful D d) ∧
      (∀ d : Development (FaceOn y u), d.connected → t.exact) ∧
      ((t.exact → JointLayout p u j) → ∀ (E : Direction u j) e, Faithful E e →
          ∀ policy, Unfolds policy e y u ↔ t.exact) :=
  h.twenty_seven privateStart 10 plates L (fun p => t.solve enough (extract p))

end
end VertexDecision.Cap.Pins
