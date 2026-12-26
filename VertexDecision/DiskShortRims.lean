import VertexDecision.RimSurface
import VertexDecision.DiskChoiceBridge
import VertexDecision.DiskShortPlate
import VertexDecision.DiskShortOrder
import VertexDecision.DiskShortPaths

namespace VertexDecision.SectorOrder
open DiskSection

theorem short_match_slots {X : Type} {key : X → Fin 3} {chart : Equiv.Perm (Fin 3)}
    {cut : Fin 3} {f : X → ShortBand.Index} (inj : Function.Injective f)
    (assigned : ∀ e, chart (ShortBand.orig cut (f e)) = key e ∧
      chart (ShortBand.orig cut (ShortBand.next (f e))) = key e)
    (L : X → ℕ) (R : ShortBand.Index → ℕ) :
    ∃ y : X → ShortBand.Index, Function.Injective y ∧ Set.range y = Set.range f ∧
      (∀ e, chart (ShortBand.orig cut (y e)) = key e ∧
        chart (ShortBand.orig cut (ShortBand.next (y e))) = key e) ∧ ClearPairs key L (R ∘ y) := by
  let _ := Fintype.ofInjective f inj
  obtain ⟨σ,same,ok⟩ := arrange key L (R ∘ f)
  refine ⟨f ∘ σ,inj.comp σ.injective,?_,fun e => ?_,ok⟩
  · ext i
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨σ x,rfl⟩
    rintro ⟨x,rfl⟩
    exact ⟨σ.symm x,congrArg f (σ.apply_symm_apply x)⟩
  exact (same e) ▸ assigned (σ e)

end VertexDecision.SectorOrder

namespace VertexDecision.Cap.Pins.StripCore
open Outline DiskSection SectorOrder
variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore)

local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Req" => A.strip.Requests A.sideLabel Parameters.tipIndex c.sel c.order c.which

class JointPlan where
  chart : Chart A.WallIndex c.sel

variable [plan : JointPlan c]

noncomputable def shortLabel (d : Disk) (e : Req d) :=
  (A.strip.address A.sideLabel c.sel c.order plan.chart Parameters.tipIndex c.which e.val).1

def ShortSorted (b : Batch Disk) (g : Disk → Fin 3) :=
  ∀ (L : ∀ d, Req d → ℕ) (R : Disk → ShortBand.Index → ℕ),
    ∃ f : ∀ d, Req d → ShortBand.Index, ∀ d, Function.Injective (f d) ∧
      (∀ e, b.sort d (ShortBand.orig (g d) (f d e)) = c.shortLabel d e ∧
        b.sort d (ShortBand.orig (g d) (ShortBand.next (f d e))) = c.shortLabel d e) ∧
      ClearPairs (c.shortLabel d) (L d) (R d ∘ f d)

variable {c} {b : Batch (UnitDisk A.WallIndex c.sel)} {g : UnitDisk A.WallIndex c.sel → Fin 3}

theorem ShortSeats.ordered (seats : c.ShortSeats b g) (eq : plan.chart = b.sort) : c.ShortSorted b g := by
  obtain ⟨f,p⟩ := seats
  intro L R
  choose y h _ k m using fun d =>
    short_match_slots (key:=c.shortLabel d) (chart:=b.sort d) (cut:=g d) (p d).1 (by unfold shortLabel; rw [eq]; exact (p d).2) (L d) (R d)
  exact ⟨y,fun d => ⟨h d,k d,m d⟩⟩

end VertexDecision.Cap.Pins.StripCore

noncomputable section
namespace VertexDecision.Cap.Outline
open DiskSection Flare Variants FrameRecover SectorOrder
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000

def ShortCovered {X Y D : Type} (r : X → ℕ) (s : Y → ℕ) (pool : D → Type)
    (labels : ∀ d, pool d → Fin 3) (left : ∀ d, pool d → ℕ) (right : D → ShortBand.Index → ℕ)
    (slots : ∀ d, pool d → ShortBand.Index) (link : X → Y → Prop) :=
  (∃ t, ∀ i k, link i k → r i = t ∨ s k = t) ∨
    ∃ d v, ∀ i k, link i k → ∃ e, labels d e = v ∧
      EitherWay (left d e) (right d (slots d e)) (r i) (s k)

theorem ShortCovered.no_alternating {X Y D : Type} {r : X → ℕ} {s : Y → ℕ} {pool : D → Type}
    {labels : ∀ d, pool d → Fin 3} {left : ∀ d, pool d → ℕ} {right : D → ShortBand.Index → ℕ}
    {slots : ∀ d, pool d → ShortBand.Index} {link : X → Y → Prop}
    (h : ShortCovered r s pool labels left right slots link)
    (ok : ∀ d, ClearPairs (labels d) (left d) (right d ∘ slots d))
    {i j : X} {k l : Y} (a : r i < r j) (b : r j < s k) (c : s k < s l)
    (one : link i k) (two : link j l) : False := by
  rcases h with ⟨t,u⟩|⟨d,v,u⟩
  · rcases u _ _ one with h|h <;> rcases u _ _ two with g|g <;> omega
  obtain ⟨e,m,w⟩ := u _ _ one
  obtain ⟨f,n,z⟩ := u _ _ two
  exact ok d e f (m.trans n.symm) _ _ _ _ a b c w z

variable {V T P B U : Type} {r : T}
    {L : Outline V T P} {special : P} {sel : Nonroot r → Fin 3}
    {order : Ordinary P sel → Bool} {chart : Chart P sel}
    [Fintype P] [Fintype T]
    {C : Walls.Base L.perm B U} {count : Fintype.card T + 2 = Fintype.card (Option P)}
    {g : UnitDisk P sel → Fin 3}

local notation "U26" => L.shortUses special sel order chart C count g
local notation "Face" => ShortF U P sel
local notation "Vert" => ShortV V P B sel


def ShortRimContact (u : ShortF U P sel → ShortV V P B sel → Prop)
    (z : ShortF U P sel → ShortV V P B sel → V2) (x : CoreV V P B sel) (i j : Face) :=
  i ≠ j ∧ FrameInvariant.Single u (.inl x) i j ∧ ShortOutsidePair i j ∧ contacts u z (.inl x) i j

theorem short_assemble_rim [Fintype U] [Fintype B] [Fintype V]
    {D : Type} {pool : D → Type} {labels : ∀ d, pool d → Fin 3}
    {left : ∀ d, pool d → ℕ} {right : D → ShortBand.Index → ℕ} {slots : ∀ d, pool d → ShortBand.Index}
    {z : Face → Vert → V2} {t : StrictTree.Tree Face}
    {d : Frame Face Vert} {a : Vert → Vert → Prop} {ori : Direction U26 a}
    {s : Face → V3 → Prop} {p : Vert → V3}
    (sphere : PolyhedralSphere s p U26 a) (faith : Faithful ori d)
    (m : StrictTree.Metric p U26 z) (up : Up d z)
    (exact : StrictTree.Exact U26 z t) (paths : ShortFollows t)
    (ok : ∀ i, ClearPairs (labels i) (left i) (right i ∘ slots i))
    (holds : ∀ x, ShortCovered (d.around (.inl x)) (d.around (.inl x))
      pool labels left right slots (ShortRimContact U26 z x)) :
    JointLayout p U26 a := by
  refine ⟨ori,d,faith,z,t,m,exact,up,(short_disk_order sphere faith exact paths).mpr ?_⟩
  intro x i j k l v a b c r s f q e h
  have ik : i ≠ k := fun g => (a.trans b).ne (congrArg (d.around v) g)
  have jl : j ≠ l := fun g => (b.trans c).ne (congrArg (d.around v) g)
  exact ((holds x).no_alternating ok a b c ⟨ik,r,f,e⟩ ⟨jl,s,q,h⟩).elim

end VertexDecision.Cap.Outline

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Flare Outline DiskSection FrameRecover Variants SectorOrder
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 300000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore) [plan : JointPlan c]

local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Cut" => splitEdge A.sideLabel c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "Pt" => ShortV (Low (R:=R)) A.WallIndex A.Bottom c.sel
local notation "Face" => ShortF U A.WallIndex c.sel


local notation "Uses" => A.strip.shortUses A.sideLabel c.sel c.order
local notation "Edge" => A.strip.shortEdge A.sideLabel c.sel c.order

variable {c} {b : Batch (UnitDisk A.WallIndex c.sel)}
    {g : UnitDisk A.WallIndex c.sel → Fin 3} {W : UnitDisk A.WallIndex c.sel → V3}


local notation "ValidFaces" => Uses b.sort A.stripBase A.tile_count g
local notation "J" => Edge b.sort A.stripBase A.tile_count g
local notation "Req" => A.strip.Requests A.sideLabel Parameters.tipIndex c.sel c.order c.which

variable (c)

def shortRequest (i : Disk) (e : Req i) : Face :=
  .inl (Seats.exterior (splitEdge A.sideLabel c.sel) (edgeOf e.val,endOf e.val))

def shortSide (i : Disk) (j : ShortBand.Index) : Face := .inr (i,ShortBand.side j)

def ShortUsesRims (u : Face → Pt → Prop) (z : Face → Pt → V2)
    (slots : ∀ i, Req i → ShortBand.Index) :=
  ∀ x, (∃ f, ∀ i j, ShortRimContact u z x i j → i = f ∨ j = f) ∨
    ∃ d k, x = socket c.sel d k ∧ ∀ i j, ShortRimContact u z x i j →
      ∃ e : Req d, c.shortLabel d e = k ∧
        EitherWay (c.shortRequest d e) (c.shortSide d (slots d e)) i j

variable {c}

theorem ShortSorted.prepare (seats : c.ShortSorted b g)
    {dir : Direction ValidFaces J} {frame : Frame Face Pt}
    (faith : Faithful dir frame) {p : Pt → V3}
    (sphere : PolyhedralSphere (FaceOn p ValidFaces) p ValidFaces J) :
    ∃ slots : ∀ i, Req i → ShortBand.Index,
      (∀ i, Function.Injective (slots i) ∧ ∀ e,
        let j := slots i e
        b.sort i (ShortBand.orig (g i) j) = c.shortLabel i e ∧
          b.sort i (ShortBand.orig (g i) (ShortBand.next j)) = c.shortLabel i e) ∧
      ∀ (z : Face → Pt → V2) (t : StrictTree.Tree Face),
      StrictTree.Metric p ValidFaces z → Up frame z → StrictTree.Exact ValidFaces z t →
      Outline.ShortFollows t → c.ShortUsesRims ValidFaces z slots → JointLayout p ValidFaces J := by
  let left := fun d (e : Req d) =>
    frame.around (.inl (socket c.sel d (c.shortLabel d e))) (c.shortRequest d e)
  let right := fun d j =>
    frame.around (.inl (socket c.sel d (b.sort d (ShortBand.orig (g d) j)))) (c.shortSide d j)
  obtain ⟨f,w⟩ := seats left right
  refine ⟨f,fun i => ⟨(w i).1,(w i).2.1⟩,?_⟩
  intro z t m up ex paths cover
  refine short_assemble_rim (L:=A.strip) (special:=A.sideLabel) (sel:=c.sel) (order:=c.order) (chart:=b.sort)
    (C:=A.stripBase) (count:=A.tile_count) (g:=g) (sphereFintype sphere) faith m up ex paths (slots:=f)
    (labels:=c.shortLabel) (left:=left) (right:=right) (fun i => (w i).2.2) ?_
  intro x
  rcases cover x with ⟨u,h⟩|⟨d,k,rfl,h⟩
  · left
    refine ⟨frame.around (.inl x) u,fun i j t => ?_⟩
    exact (h i j t).imp (congrArg _) (congrArg _)
  right
  refine ⟨d,k,fun i j t => ?_⟩
  obtain ⟨e,r,pos⟩ := h i j t
  refine ⟨e,r,?_⟩
  dsimp only [left,right]
  rw [((w d).2.1 e).1,r]
  rcases pos with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨congrArg _ a,congrArg _ b⟩
  exact .inr ⟨congrArg _ a,congrArg _ b⟩

end
end VertexDecision.Cap.Pins.StripCore
