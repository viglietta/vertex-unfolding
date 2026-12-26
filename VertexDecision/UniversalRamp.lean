import VertexDecision.UniversalRampClear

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

private theorem sides_available (op : c.Opening B) (wide : margin A C ≤ B)
    (metric : A.congruent C (outlineFloor c.p)) (q : A.Clean C g) (s : South A g t)
    (order : Marks marks₀) :
    ∃ w : Bool → V3 → V2, ∀ i : Bool, Gate (StartFace (Sum.inr i)) (Base (rootPin A i)) (Exit i) i (g (rootPin A i)) (g A.root) B (marks₀ (coreStart Cut (Sum.inr i))) (w i) := by
  apply Classical.axiomOfChoice
  intro i
  obtain ⟨W,d,α,h,r,ε,x,y,T,e⟩ := op.template marks₀ order i
  refine T.open_gate ?_ ((s.small q).trans wide) s.pos ?_
  · cases i
    · exact s.east
    exact rfl
  rw [e]
  have same := (pin_same A i).symm
  exact (metric _ _ same).le.trans ((q.rigid _ _ same).ge.trans (s.size i))

theorem Opening.launch (op : c.Opening B) (wide : margin A C ≤ B)
    (metric : A.congruent C (outlineFloor c.p)) (q : A.Clean C g)
    (s : South A g t) (m : Core → FaceTriple) (order : Marks m) :
    ∃ f : Start U → V3 → V2, c.Launch m f := by
  obtain ⟨w,sides⟩ := sides_available op wide metric q s order
  obtain ⟨u,coords⟩ := q.copy.realize metric
  have eq (i) : Print (Sum.elim u w) (.inl i) = A.printFace g i := by
    change polygon (StartFace (.inl i)) (u i) = _
    rw [op.base]
    exact at_corner u coords i
  have nw := open_separate (u:=u) sides
  refine ⟨Sum.elim u w,?_,?_,?_,?_,?_,?_,nw,fun b => (sides b).endPt,?_,?_,
    end_almost wide q s eq sides, ramp_size q wide op.base coords sides⟩
  · rintro (i|i) x y hx hy
    · rw [op.base] at hx hy
      obtain ⟨a,rfl,rfl⟩ := (base_corner _ _).mp hx
      obtain ⟨b,hb,rfl⟩ := (base_corner _ _).mp hy
      change sq2 (u (A.owner a) (Base a) - u (A.owner a) (Base b)) = _
      rw [coords,← hb,coords,q.rigid _ _ hb.symm]
      exact (metric _ _ hb.symm).symm
    exact (sides i).rigid _ _ hx hy
  · rintro (i|i)
    · obtain ⟨a,b,rfl,same,p,r,h⟩ := order.1 i
      change (m (.inl (A.owner a))).positive (u (A.owner a))
      rw [h]
      apply FaceTriple.determinant.mpr
      have j : u (A.owner a) (Base (A.along a)) = g (A.along a) :=
        by simpa only [A.stays] using coords (A.along a)
      have k : u (A.owner a) (Base b) = g b :=
        by simpa only [← same] using coords b
      change 0 < Cell.turn (u (A.owner a) (Base a)) (u (A.owner a) (Base (A.along a)))
        (u (A.owner a) (Base b))
      simp only [j,k,coords]
      exact q.direct _ _ same p r
    exact (sides i).direct
  · intro k
    have left := coords (A.pin (.inl k))
    have right := coords (A.pin (.inr k))
    rw [A.first] at left
    rw [A.second,← A.joint] at right
    refine ⟨left.trans ((q.pin k).trans right.symm),?_⟩
    change Print (Sum.elim u w) (.inl (A.graph.left k)) ∩
      Print (Sum.elim u w) (.inl (A.graph.right k)) = {u (A.graph.left k) (Base (A.pin (.inl k)))}
    rw [eq,eq,q.joined,left]
  · intro i j ne non
    rw [eq,eq]
    exact q.gap _ _ ne non
  · intro b
    have p := coords (rootPin A b)
    rw [pin_same] at p
    have root : StartFace (.inl (A.owner A.root)) (Base (rootPin A b)) := by
      rw [op.base]
      exact (base_corner _ _).mpr ⟨_,pin_same A b,rfl⟩
    refine ⟨root,(sides b).pin,p.trans (sides b).atPin.symm,?_⟩
    change Print (Sum.elim u w) (.inl (A.owner A.root)) ∩
      Print (Sum.elim u w) (.inr b) = {u (A.owner A.root) (Base (rootPin A b))}
    rw [eq,p]
    exact s.touch q (sides b)
  · intro i b ne
    rw [eq]
    exact s.detached (sides b) i ne
  · intro b i h
    exact (end_max wide q s eq sides b i _ h).2 rfl
  · intro e
    have p := end_in (u:=u) sides false
    change w false (Exit false) = w true (Exit true) at e
    rw [e] at p
    exact Set.disjoint_left.mp nw p (end_in (u:=u) sides true)

theorem prepare_open {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
    {δ : ℝ → ℝ} {w : U → ℝ} (up : A.UprightFamily X pos δ w)
    (rise : (pos 0 (A.point A.plates.start)).2.2 < (pos 0 (A.point A.root)).2.2)
    (metric : ∀ d, A.congruent C (pos d)) :
    ∃ c : A.StripCore, A.congruent C (outlineFloor c.p) ∧
      ∀ {g t}, A.Clean C g → South A g t →
        ∀ m : CoreF U A.WallIndex c.sel → FaceTriple, StripSign.Cap.Pins.CoreOrder A c.sel c.p m →
          ∃ f : Start U → V3 → V2, c.Launch m f := by
  obtain ⟨c,d,_,eq,_,_,op⟩ := prepare up (margin A C) rise
  have v : A.congruent C (outlineFloor c.p) := by rw [eq]; exact metric d
  exact ⟨c,v,fun q s => op.launch le_rfl v q s⟩

end
end VertexDecision.Cap.Pins.StripCore
