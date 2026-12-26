import VertexDecision.JetPlane

noncomputable section
namespace VertexDecision.Jet
open Flare Plane Slice Cap Cap.Pins Cap.Plates Filter _root_.Topology
open scoped Classical

variable {n k e : ℕ} {t u : ℝ}
variable (j : Fine n k e t) (p : 0 < u) (s : u ≤ t)
include j p s

theorem Fine.clean {Z F V W : Type} [Finite Z] {B : Blocks Z F V W}
    {Y : ℝ → V → V2} {X : V → V2}
    (a : ∀ v, Ray n k e t (fun i => Y i v) (X v)) (q : B.CleanPlan (Y u)) :
    B.CleanPlan X := by
  refine ⟨fun z w e l m => j.turn p s (a _) (a _) (a _) (q.1 z w e l m),?_⟩
  intro v w ne
  rcases q.2 v w ne with r|⟨r,c,l,d⟩
  · exact .inl r
  right
  have split : Strict (B.Located (Y u)) {z | B.block z = v} {z | B.block z = w} :=
    ⟨r,c,fun z m => sub_pos.mp (l z m),fun z m => sub_neg.mp (d z m)⟩
  obtain ⟨r',c',l',d'⟩ := j.strict p s
    (Y := fun i => B.Located (Y i)) (Z := B.Located X) (fun z => a (B.start z)) split
  exact ⟨r',c',fun z m => sub_pos.mpr (l' z m),fun z m => sub_neg.mpr (d' z m)⟩

variable {U K R : Type} {A : Pins U K R} [Fintype R] {X : A.Bottom → V2}
variable {Z : Belt R → V2} {H ε : ℝ} {pos : A.Bottom → V3}

theorem Fine.safe {Y : ℝ → A.Yard → V2} {L : A.Yard → V2}
    (a : ∀ v, Ray n k e t (fun i => Y i v) (L v)) (q : A.Safe (Y u)) :
    A.Safe L := by
  let : Fintype A.Bottom := Fintype.ofSurjective _ A.point_onto
  have g := fun {S T} => j.strict p s (Y := Y) (Z := L) (S := S) (T := T) a
  exact ⟨⟨fun v w h m => g (q.1.distant v w h m),fun v w h m => g (q.1.absent v w h m),
    fun v w h m l => g (q.1.far v w h m l)⟩,fun x =>
    ⟨fun v r => j.turn p s (a _) (a _) (a _) ((q.2 x).base v r),
      fun v r => j.turn p s (a _) (a _) (a _) ((q.2 x).head v r),
      fun v r => j.turn p s (a _) (a _) (a _) ((q.2 x).tail v r)⟩⟩

omit p s in
theorem Fine.low [Fintype U] (kp : 1 ≤ k) (q : A.Drawing X) (span : A.SpanX X)
    (w : 0 < ε) (big : ∀ b, (pos b).2.2 < H)
    (x : ∀ b, SmallRat2 n (X b)) (z : ∀ b, SmallRat n (H-(pos b).2.2))
    (d : ∀ i, SmallRat n ((A.site X (A.along i)).1-(A.site X i).1)) (m : SmallRat n (ε^2))
    (a : ∀ v, Ray n k e t (fun i => A.lowAt X i v) (Z v)) :
    A.Neat X Z ε ∧ A.Safe (A.packed X Z) ∧ A.Folded X pos H Z := by
  obtain ⟨u,⟨⟨l,h,b⟩,p⟩,s⟩ := (((q.safe.and ((q.neat span w).and q.approaches)).and
    (self_mem_nhdsWithin : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y)).and
      ((gt_mem_nhds j.probe.pos).filter_mono nhdsWithin_le_nhds)).exists
  have t' : u ≤ t := le_of_lt s
  have fixed (b : A.Bottom) := Ray.fixed (x b) j.probe.pos kp (e := e)
  have r (v : A.Yard) : Ray n k e t (fun i => A.packed X (A.lowAt X i) v) (A.packed X Z v) := by
    rcases v with b|v|⟨v,q,i⟩
    · exact fixed b
    · exact a v
    exact a (if q then A.plates.march v else v)
  have bend := h.folded q span b big
  refine ⟨⟨j.clean p t' (Y := A.lowAt X) a h.blocks,
    fun z b e => j.turn p t' (fixed _) (a _) (a _) (h.around z b e),
    fun i => j.trimmed p t' (a _) (a _) (x _).1 (d i) kp (h.trim i),
    fun v => j.radius p t' (a _) (fixed _) m (h.near v)⟩,
    j.safe p t' (Y := fun i => A.packed X (A.lowAt X i)) r l,?_,?_⟩
  · intro v
    exact ((a v).turn (a _) (a _) j.probe.pos j.probe.small).ne j.orient p t' (bend.join v)
  intro i
  exact j.crease p t' (a _) (a _) (x _) (x _) kp (z _) (z _) (bend.base i)

end VertexDecision.Jet
