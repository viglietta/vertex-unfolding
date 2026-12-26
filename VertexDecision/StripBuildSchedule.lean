import VertexDecision.StripBuildLift

noncomputable section
namespace VertexDecision.Branches.Dock
open Cap Cap.Links DiskSection

variable {D E : Type} [Fintype D] (m : Dock D E)

structure Descending (M B : ℝ) (N : ℕ) (t : D → ℝ) : Prop where
  large : ∀ d, 4*M*B ≤ t d
  drop : ∀ u v, m.away u → m.G.exit u v →
    1000000*(N:ℝ)*M*t (m.G.port (opp v)) ≤ t (m.G.port u)

theorem make_heights (M B L : ℝ) (N : ℕ) (big : 10000 ≤ M)
    (exact : M ∈ rationals) (n : 1 ≤ N) :
    ∃ t : D → ℝ, m.Descending M B N t ∧
      (∀ i, 0 < t i) ∧ (∀ i, t i ∈ rationals) ∧ (∀ i, L ≤ t i) := by
  let r := 1000000*(N:ℝ)*M
  have real : 1 ≤ (N:ℝ) := by exact_mod_cast n
  have wide : 1 ≤ r := by
    unfold r
    nlinarith only [real,big]
  have inside : r ∈ rationals :=
    rationals.mul_mem (rationals.mul_mem (by exact_mod_cast natCast_mem rationals 1000000)
      (natCast_mem rationals N)) exact
  obtain ⟨z,hz⟩ := exists_nat_gt (max L (4*M*B))
  have p : 0 < (z:ℝ)+1 := by positivity
  let t := fun i => ((z:ℝ)+1)*r^(m.depth i)
  have bound (i) : max L (4*M*B) ≤ t i :=
    hz.le.trans ((le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right p.le (one_le_pow₀ wide)))
  refine ⟨t,⟨fun i => (le_max_right _ _).trans (bound i),?_⟩,?_,?_,
    fun i => (le_max_left _ _).trans (bound i)⟩
  · intro u v out step
    have lt : m.depth (m.G.port (opp v)) < m.depth (m.G.port u) := by
      rw [m.depth_eq (m.next_away out step).2,m.depth_eq out]
      exact child_smaller m.tree step
    have a := pow_le_pow_right₀ wide lt
    unfold t
    rw [pow_succ] at a
    exact (show r*((z+1:ℝ)*r^m.depth (m.G.port (opp v))) =
      (z+1:ℝ)*(r^m.depth (m.G.port (opp v))*r) by ring).le.trans (mul_le_mul_of_nonneg_left a p.le)
  · exact fun i => mul_pos p (pow_pos (zero_lt_one.trans_le wide) _)
  · exact fun i => rationals.mul_mem (rationals.add_mem (natCast_mem rationals z) rationals.one_mem)
      (rationals.pow_mem inside _)

omit [Fintype D] in
theorem Descending.pocket {M B : ℝ} {N : ℕ} {t : D → ℝ} (a : m.Descending M B N t)
    (big : 10000 ≤ M) (base : 1 ≤ B)
    {u v : End E} (out : m.away u) (step : m.G.exit u v) :
    B+4000*(N:ℝ)*M*t (m.G.port (opp v)) < t (m.G.port u)/8 := by
  linarith only [a.drop u v out step,a.large (m.G.port u),base,
    mul_le_mul_of_nonneg_right big (zero_le_one.trans base)]

end VertexDecision.Branches.Dock

namespace VertexDecision.Cap.Pins
open Flare Outline DiskSection
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    {P : A.Ancestry} {C : R → Tilt.P2} {w : U → ℝ}

namespace StripCore
variable (c : A.StripCore)
local notation "Graph" => A.strip.structureGraph A.sideLabel c.G c.sel c.order
local notation "Cut" => splitEdge A.sideLabel c.sel
local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Face" => A.FinalFaces c.sel
local notation "Pt" => A.FinalVertices c.sel

def Scheduled (B : ℝ) (b : Batch Disk) :=
  c.fixedTips b b.t ∧
  ∃ seats : Seats Graph, let m := seats.dock (exact_tree _ _ _ _ c.ready.spans) Cut b
    m.Descending c.M B (Fintype.card Face+1) b.t ∧
    seats.point (rimPos c.sel c.p) = A.strip.pin A.sideLabel c.sel c.order c.p
      Parameters.tipIndex c.which

theorem descending_shell
    (privateStart : ∀ k, A.pin k ≠ A.plates.start)
    (n : ℕ) (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ n) (B : ℝ) :
    ∃ (b : Batch Disk) (x : Pt → ETR.Point) (a : ℕ),
      c.Scheduled B b ∧ 0 < a ∧ ETR.spatial ∘ x = Dilation.mul (a:ℝ) (install c.sel c.p b) ∧
      c.lifted b n (ETR.spatial ∘ x) ∧
      (∀ law, Dilation.realizes (install c.sel c.p b) (c.uses b) law ↔
        Dilation.realizes (ETR.spatial ∘ x) (c.uses b) law) := by
  obtain ⟨s,e⟩ := A.strip.allocate A.sideLabel c.sel c.order c.p Parameters.tipIndex c.which
    c.G c.ready.hits
  obtain ⟨pilot,_⟩ := c.ready.construct
  let m := s.dock (exact_tree _ _ _ _ c.ready.spans) Cut pilot
  obtain ⟨t,drop,p,q,le⟩ := m.make_heights c.M B c.t (Fintype.card Face+1)
    c.ready.space.big c.ready.scale (Nat.succ_pos _)
  obtain ⟨b,x,a,tips,pa,eq,h,laws⟩ := c.integer_lift privateStart n plates t p q le
  obtain ⟨r,rfl,g⟩ := tips
  exact ⟨b,x,a,⟨⟨r,rfl,g⟩,s,⟨drop.large,drop.drop⟩,e⟩,pa,eq,h,laws⟩

end StripCore

theorem Prototype.strip_shell (h : Prototype P C w)
    (privateStart : ∀ k, A.pin k ≠ A.plates.start)
    (n : ℕ) (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ n) (L : ℝ) :
    ∃ c : A.StripCore,
      A.congruent (Tilt.real2 ∘ C) (outlineFloor c.p) ∧ 8*(L+4*c.L) ≤ c.t ∧
      ∀ B : ℝ, ∃ (b : Batch (UnitDisk A.WallIndex c.sel))
        (x : A.FinalVertices c.sel → ETR.Point) (a : ℕ),
        c.Scheduled B b ∧ 0 < a ∧ ETR.spatial ∘ x = Dilation.mul (a:ℝ) (install c.sel c.p b) ∧
        c.lifted b n (ETR.spatial ∘ x) ∧
        (∀ law, Dilation.realizes (install c.sel c.p b) (c.uses b) law ↔
          Dilation.realizes (ETR.spatial ∘ x) (c.uses b) law) := by
  obtain ⟨q,F,up,same⟩ := h.space
  obtain ⟨c,d,_,eq,_,large⟩ := up.strip_prepare L
  exact ⟨c,by rw [eq]; exact same d,large,c.descending_shell privateStart n plates⟩

theorem Prototype.axis_core (h : Prototype P C w) (axis : A.DistinctX (Tilt.real2 ∘ C))
    (L : ℝ) :
    ∃ (F : U → Tilt.P2) (c : A.StripCore) (d : ℝ),
      ScalarQ d ∧ outlineFloor c.p = A.solid C F d ∧ A.congruent (Tilt.real2 ∘ C) (outlineFloor c.p) ∧
      A.Upright (A.view C F d) (A.solid C F d) (Tilt.scale d) w ∧ 8*(L+4*c.L) ≤ c.t := by
  obtain ⟨F,u⟩ := draw_tree h.faces axis h.incoming
  have up := A.ready_family C F w ⟨u,h.width,h.span⟩ (fun i =>
    axis i _ (A.stays i).symm (A.plates.next_ne i).symm)
  obtain ⟨c,d,q,eq,valid,large⟩ := up.strip_prepare L
  refine ⟨F,c,d,q,eq,?_,valid,large⟩
  rw [eq]
  exact fun x y e => A.solid_distance _ _ _ _ _ e

end
end VertexDecision.Cap.Pins
