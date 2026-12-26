import VertexDecision.UniversalRampBudget

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open WallLine Branches Flare Outline DiskSection Cap.Links
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option Elab.async false

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    {c : A.StripCore}
local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Cut" => splitEdge A.sideLabel c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "Peg" => A.strip.pin A.sideLabel c.sel c.order c.p Parameters.tipIndex c.which
local notation "Core" => CoreF U A.WallIndex c.sel

local notation "StartFace" => Branches.initial Wall Cut
local notation "Exit" => (fun (i : Bool) => Peg (Cut,i))
local notation "Print" => (fun (f : Start U → V3 → V2) (i : Start U) => polygon (StartFace i) (f i))
local notation "Base" => (fun (x : R) => outlineFloor c.p (A.point x))
local notation "Marks" => StripSign.Cap.Pins.CoreOrder A c.sel c.p

variable {B t : ℝ} {g C : R → V2} {marks₀ : CoreF U A.WallIndex c.sel → FaceTriple}
    {u : U → V3 → V2} {w : Bool → V3 → V2}
local notation "Plan" => Sum.elim u w

theorem open_separate (sides : ∀ i : Bool, Gate (StartFace (Sum.inr i)) (Base (rootPin A i)) (Exit i) i (g (rootPin A i)) (g A.root) B (marks₀ (coreStart Cut (Sum.inr i))) (w i)) : Disjoint (Print Plan (.inr false)) (Print Plan (.inr true)) := by
  exact Set.disjoint_left.mpr fun _ l r => (Gate.west (sides false) l).not_ge (Gate.east (sides true) r)

theorem end_in (sides : ∀ i : Bool, Gate (StartFace (Sum.inr i)) (Base (rootPin A i)) (Exit i) i (g (rootPin A i)) (g A.root) B (marks₀ (coreStart Cut (Sum.inr i))) (w i)) (b : Bool) : w b (Exit b) ∈ Print Plan (.inr b) :=
  subset_convexHull ℝ _ ⟨_,(sides b).endPt,rfl⟩

theorem end_max (wide : margin A C ≤ B) (q : A.Clean C g) (s : South A g t)
    (eq : ∀ i, Print Plan (.inl i) = A.printFace g i)
    (sides : ∀ i : Bool, Gate (StartFace (Sum.inr i)) (Base (rootPin A i)) (Exit i) i (g (rootPin A i)) (g A.root) B (marks₀ (coreStart Cut (Sum.inr i))) (w i)) (b : Bool) (i : Start U) (z : V2) (h : z ∈ Print Plan i) :
    let dir := fun p : V2 => polarity b*(p.1-(g (rootPin A b)).1)
    dir z ≤ dir (w b (Exit b)) ∧ (dir z = dir (w b (Exit b)) → i = .inr b) := by
  have goal := (sides b).outside
  intro dir
  rcases i with j|j
  · rw [eq] at h
    have p := (s.inside q wide b j h).trans_le goal
    exact ⟨p.le,fun e => (p.ne e).elim⟩
  by_cases beq : j = b
  · subst j
    exact ⟨(sides b).score h,fun _ => rfl⟩
  have wb := end_in (u:=u) sides b
  suffices ht : dir z < dir (w b (Exit b)) from ⟨ht.le,fun e => (ht.ne e).elim⟩
  cases j <;> cases b
  · contradiction
  · have f := (sides false).west h
    have v := (sides true).east wb
    change 1*(z.1-(g (rootPin A true)).1) < 1*((w true (Exit true)).1-(g (rootPin A true)).1)
    linarith only [f,v]
  · have f := (sides false).west wb
    have v := (sides true).east h
    change -1*(z.1-(g (rootPin A false)).1) < -1*((w false (Exit false)).1-(g (rootPin A false)).1)
    linarith only [f,v]
  contradiction

theorem end_almost (wide : margin A C ≤ B) (q : A.Clean C g) (s : South A g t)
    (eq : ∀ i, Print Plan (.inl i) = A.printFace g i)
    (sides : ∀ i : Bool, Gate (StartFace (Sum.inr i)) (Base (rootPin A i)) (Exit i) i (g (rootPin A i)) (g A.root) B (marks₀ (coreStart Cut (Sum.inr i))) (w i)) : Cell.Almost (c.ramp Plan) (w false (Exit false))
    (w true (Exit true)) (DiskArms.tilt c.M) := by
  have sup (b : Bool) : Cell.Support (c.ramp Plan) (w b (Exit b)) (polarity b,0) := by
    refine ⟨Set.mem_iUnion.mpr ⟨.inr b,end_in (u:=u) sides b⟩,?_,?_⟩
    · cases b <;> norm_num [polarity,Prod.ext_iff]
    intro z h
    obtain ⟨i,m⟩ := Set.mem_iUnion.mp h
    have v := (end_max wide q s eq sides b i z m).1
    simp only [dot2,zero_mul,add_zero]
    linarith only [v]
  have mp : 0 < c.M := by linarith only [c.ready.space.big]
  refine ⟨_,_,sup false,sup true,?_,?_⟩
  · norm_num [dot2,polarity]
  norm_num [Plane.det,dot2,polarity,DiskArms.tilt]
  positivity

end
end VertexDecision.Cap.Pins.StripCore
