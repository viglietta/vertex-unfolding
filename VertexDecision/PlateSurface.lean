import VertexDecision.TenTrimTheorem
import VertexDecision.RimSurface

namespace VertexDecision.Variants
open Flare FrameRecover

theorem JointLayout.all_policies {F V : Type} [Fintype F] [Fintype V]
    {p : V → V3} {u : F → V → Prop} {a : V → V → Prop}
    (ok : JointLayout p u a) (sphere : PolyhedralSphere (FaceOn p u) p u a)
    (E : Direction u a) (e : Frame F V) (g : Faithful E e) (policy : Policy) :
    Unfolds policy e p u := by
  obtain ⟨D,d,f,z,t,m,r,up,surf⟩ := ok
  have v : Unfolds policy d p u ↔ True := by
    apply all_from_extremes sphere.distinct
    · exact fun _ => ⟨z,t,_,m,r,contact_groups m r,up,surf⟩
    exact fun _ _ => trivial
  exact FrameInvariant.change_frame sphere f g policy (v.mpr trivial)

end VertexDecision.Variants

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

theorem Prototype.plate_surface (h : Prototype P C w)
    (privateStart : ∀ k, A.pin k ≠ A.plates.start)
    (n : ℕ) (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ n) (L : ℝ) :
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
      (∀ d : Development (FaceOn y u), d.connected → A.Paper (Tilt.real2 ∘ C)) ∧
      (∀ (E : Direction u j) e, Faithful E e → ∀ policy,
        Unfolds policy e y u → A.Paper (Tilt.real2 ∘ C)) ∧
      (∀ (E : Direction u j) e, Faithful E e →
        ∃ slots : ∀ i, A.strip.Requests A.sideLabel Parameters.tipIndex c.sel c.order c.which i →
            Trim.Index,
        (∀ i, Function.Injective (slots i) ∧ ∀ r,
          let k := slots i r
          b.sort i (Trim.orig (g i) k) = c.rimLabel i r ∧
            b.sort i (Trim.orig (g i) (Trim.next k)) = c.rimLabel i r) ∧
        ∀ z t, StrictTree.Metric y u z → Up e z → StrictTree.Exact u z t →
        Outline.Follows t → c.UsesRims u z slots →
        ∀ (E' : Direction u j) e', Faithful E' e' → ∀ policy, Unfolds policy e' y u) := by
  obtain ⟨c,b,g,W,x,a,large,sched,seats,room,pos,eq,sphere,sides,degree,maxp,low,paths,frame,neg,_⟩ :=
    h.twenty_seven privateStart n plates L (yes:=A.Paper (Tilt.real2 ∘ C)) id
  refine ⟨c,b,g,W,x,a,large,sched,seats,room,pos,eq,sphere,sides,degree,maxp,low,paths,frame,neg,?_,?_⟩
  · exact fun _ _ _ _ ⟨d,conn,_⟩ => neg d conn
  intro E e faith
  obtain ⟨f,inject,doit⟩ := seats.prepare faith sphere
  refine ⟨f,inject,?_⟩
  intro z t m up ex path cov
  exact (doit z t m up ex path cov).all_policies sphere

end
end VertexDecision.Cap.Pins
