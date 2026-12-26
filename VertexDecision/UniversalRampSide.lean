import VertexDecision.UniversalRampGate

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Branches Flare Outline DiskSection Cap.Links
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option Elab.async false

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore)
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

structure Opening (B : ℝ) : Prop where
  base : ∀ i, StartFace (.inl i) = A.baseFace (outlineFloor c.p) i
  template : ∀ m : Core → FaceTriple, Marks m → ∀ b : Bool,
    ∃ C d α h r ε a y, Template (StartFace (.inr b)) (Base (rootPin A b)) (Exit b) b B
      (m (coreStart Cut (.inr b))) C d α h r ε a y ∧ C.position d y = Base A.root

open Parameters WallLine
open StripSide.Cap.Pins.Parameters (faceWall joined armPin floorPoint seats)

variable {D : A.Parameters} {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
    {δ : ℝ → ℝ} {w : U → ℝ} {ε h r d B : ℝ}
    {v : Apex A} {T : A.Tile} {sel : Nonroot T → Fin 3}
    {order : Ordinary A.WallIndex sel → Bool} {C : Cladding A.WallIndex sel}
    {which : Ordinary A.WallIndex sel → Row → Bool → Bool}

local notation "SW" => A.plates.faceLabel
local notation "SS" => splitEdge SW sel
local notation "SF" => StripSide.Cap.Pins.foundation A
local notation "H" => (fun b => host SW b SW)
local notation "J" => StripSide.Cap.Pins.Parameters.joined order (pos d) v C
local notation "P" => StripSide.Cap.Pins.Parameters.armPin order C which (pos d) v

private theorem face (b : Bool) :
    Branches.initial J SS (.inr b) =
      StripSide.Cap.Pins.Parameters.faceWall order (pos d) v C (H b) := by
  cases b <;> simp [Branches.initial,StripSide.Cap.Pins.Parameters.faceWall,host,wallIndex,
    exchange,splitEdge,Shell.firstWall,Shell.filler]

omit [Fintype K] [Fintype U] in
private theorem start_label (b : Bool) :
    (SF).floor (H b) = A.point (rootPin A b) ∧
    (SF).floor (A.strip_outline.succ (H b)) = A.point A.root ∧
    A.plates.mark (A.strip_outline.succ (H b)) = A.plates.march (A.plates.mark (H b)) := by
  have t : A.plates.along A.plates.start = A.plates.root := A.plates.along.apply_symm_apply _
  have e : A.plates.mark (A.strip_outline.succ (H b)) =
      A.plates.march (A.plates.mark (H b)) := by
    rw [show A.strip_outline.succ = A.plates.walk from funext A.strip_order,A.plates.marked]
  refine ⟨?_,?_,e⟩
  · cases b
    · exact rfl
    simp only [host,ite_true,and_self]
    exact congrArg A.plates.point t
  change A.plates.ground (A.plates.mark (A.strip_outline.succ (H b))) = _
  rw [e]
  cases b
  · exact congrArg A.plates.point t
  simp only [host,ite_true,and_self]
  exact congrArg A.plates.point t

theorem starting_template
    (g : D.Built X pos δ w ε) (k : D.Aligned X pos ε d) (u : A.Upright (X d) (pos d) (δ d) w)
    (m : StripSide.Cap.Pins.Parameters.Attached D X pos δ h r d v)
    (safe : ∀ j, WallLine.Safe (D.frame X pos d j) (δ d) (D.rate j) h r ε)
    (small : h ≤ 1/2) (tall : 4*(B+1) ≤ D.H-(pos d (A.point A.root)).2.2)
    (rise : 4*ε < (pos d (A.point A.root)).2.2 - (pos d (A.point A.plates.start)).2.2)
    (mk : CoreF U A.WallIndex sel → FaceTriple)
    (marks : StripSign.Cap.Pins.CoreOrder A sel (Parameters.assign (pos d) v C) mk) (b : Bool) :
    ∃ W l α h r ε a y, Template (Branches.initial J SS (.inr b))
        (pos d (A.point (rootPin A b))) (P (SS,b)) b B (mk (coreStart SS (.inr b)))
        W l α h r ε a y ∧ W.position l y = pos d (A.point A.root) := by
  let j := H b
  let j' := A.strip_outline.succ j
  let W := D.frame X pos d j
  let a := StripSide.Cap.Pins.Parameters.floorPoint D X pos d j j
  let y := StripSide.Cap.Pins.Parameters.floorPoint D X pos d j j'
  obtain ⟨e₀,e₁,e₂⟩ := start_label (A:=A) b
  have grow := (StripSide.Cap.Pins.Parameters.Built.rising g k).1
  have f := grow.mount j
  have left : W.position (δ d) a = pos d (A.point (rootPin A b)) :=
    (StripSide.Cap.Pins.Parameters.seats (D:=D) u j _ f.fromA).trans (congrArg _ e₀)
  have right : W.position (δ d) y = pos d (A.point A.root) :=
    (StripSide.Cap.Pins.Parameters.seats (D:=D) u j _ f.fromB).trans (congrArg _ e₁)
  have first : a.2 = D.H-(pos d (A.point (rootPin A b))).2.2 :=
    congrArg (fun x => D.H-(pos d x).2.2) e₀
  have last : y.2 = D.H-(pos d (A.point A.root)).2.2 :=
    congrArg (fun x => D.H-(pos d x).2.2) e₁
  have chosen := StripSide.Cap.Pins.Parameters.Attached.peg (order:=order) (C:=C)
    (which:=which) m SW b
  rw [face,splitEdge,chosen]
  have use := StripSide.Cap.Pins.Parameters.Attached.actual (order:=order) (C:=C) m j
  refine ⟨W,δ d,D.rate j,h,r,ε,a,y,?_,right⟩
  refine ⟨safe j,small,?_,?_,Foot.rail ⟨sub_pos.mpr f.belowA,.inl (grow.inward j)⟩,
    ?_,?_,?_,?_,left,rfl,?_,?_,?_⟩
  · rw [show W.plan a = _ from f.fromA]
    exact k.neat.near (A.plates.mark j)
  · rw [show W.plan y = _ from f.fromB]
    change sq2 (D.low X pos d (A.plates.march (A.plates.mark j)) -
      X d (A.plates.ground (A.plates.mark (A.strip_outline.succ j)))) < ε^2
    rw [show A.plates.mark (A.strip_outline.succ j) = _ from e₂]
    exact k.neat.near _
  · rw [first]
    cases b
    · change 4*(B+1) ≤ D.H-(pos d (A.point A.plates.start)).2.2
      linarith only [tall,rise,g.positive]
    exact tall
  · split
    · rename_i t
      have q : (SF).floor j' = (SF).floor j := e₁.trans ((congrArg A.point (show A.root = rootPin A b by simp [rootPin,t])).trans e₀.symm)
      unfold y a StripSide.Cap.Pins.Parameters.floorPoint StripSide.Cap.Pins.planFoot
        StripSide.Cap.Pins.planZ
      rw [q]
    · rw [first,last]
      rename_i t
      simp only [rootPin,ite_eq_right t]
      linarith only [rise]
  · exact (use _).mpr (.inl (congrArg (pos d) e₀.symm))
  · exact (use _).mpr (.inr (.inr (.inr (.inr ⟨b,SW,b,rfl,rfl⟩))))
  · exact StripSide.Cap.Pins.Parameters.Attached.profile g k u m j (safe j).small
  · intro x hx
    obtain ⟨z,q,eq⟩ :=
      (StripSide.Cap.Pins.Parameters.Attached.frame (C:=C) (order:=order) g k u m j x).mp hx
    rcases q with rfl|rfl|rfl|rfl|⟨i,p,t,_,rfl⟩
    · exact .inl (eq.symm.trans left)
    · exact .inr (.inl eq.symm)
    · exact .inr (.inr ⟨_,.inl rfl,eq⟩)
    · exact .inr (.inr ⟨_,.inr (.inl rfl),eq⟩)
    exact .inr (.inr ⟨_,.inr (.inr ⟨_,(safe j).small.shifts i t,rfl⟩),eq⟩)
  · have h := marks.2 b
    obtain ⟨l,r⟩ := StripSide.Cap.Pins.Parameters.Attached.home (C:=C) m j
    apply h.trans
    change FaceTriple.mk (pos d ((SF).floor j)) (readTop v C (A.strip_outline.ridge sel j))
      (readTop v C (A.strip_outline.ridge sel (A.strip_outline.succ j))) = _
    rw [l,r,show (SF).floor j = _ from e₀]

end
end VertexDecision.Cap.Pins.StripCore
