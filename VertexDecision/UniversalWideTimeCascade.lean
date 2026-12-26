import VertexDecision.UniversalWideTimeBeacon

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.WideTime
open Cap Cap.Plates
open VertexMachine.Param.PinsTime (side tok)
open VertexMachine.Board (prod)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Cap Cap.Outline Cap.Pins Flare DiskSection
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 350000
variable {U K R : Type} [Fintype R] [Fintype U] [Fintype K]
    {A : Pins U K R} {sel : Nonroot A.strip.root → Fin 3}

open Branches Cap.Links
variable {d : Slip A sel} {task : Prop} (h : Roster A d task)

local notation "Disk" => UnitDisk A.WallIndex sel
local notation "Graph" => A.strip.structureGraph A.sideLabel h.G sel h.order
local notation "Cut" => splitEdge A.sideLabel sel
local notation "Wall" => A.strip.coreFace A.sideLabel sel h.order A.stripBase A.tile_count h.core.p


theorem quotaBound {X Y D E F : Type} [Fintype F] [Fintype D] [DecidableEq D]
    (q : Alg.Data X Y D E F) (a : ∀ i, i ∈ q.faces) (p : q.net.Complete) :
    Fintype.card (F ⊕ D × DiskMap.Panel)+1 ≤ quota q := by
  have g : q.faces.toFinset = Finset.univ := by ext; simp [a]
  have b : Fintype.card F ≤ q.faces.length := by
    simpa [g] using List.toFinset_card_le q.faces
  rw [Fintype.card_sum,Fintype.card_prod,
    show Fintype.card DiskMap.Panel = 56 by simp [DiskMap.Panel,Index],quota,p.size]
  omega

include h in
theorem Roster.covered : Fintype.card (A.FinalFaces sel)+1 ≤ quota d :=
  quotaBound d h.listed.all h.full

theorem roomSize {U E D : Type} {u : Fintype U} {e : Fintype E}
    {M δ : ℝ} {walls : Shell.Core U E → Flare.V3 → Prop} {rim : D → Fin 3 → Flare.V3} {s : E}
    (a : @Shell.Clear U E D u e M δ walls rim s) :
    0 < δ ∧ (∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ δ^2) :=
  ⟨a.positive,a.small⟩

theorem Roster.ceiling : 0 < 4*h.L := (roomSize h.ready.clear).1

theorem Roster.spread :
    let z := (2:ℝ)^exponent d.bits (quota d)
    (d.t:ℝ) ≤ z ∧ 4*(d.m:ℝ)*h.core.allowance ≤ z ∧
      1000000*(↑(Fintype.card (A.FinalFaces sel)+1):ℝ)*(d.m:ℝ) ≤ z := by
  intro z
  have b := margins (N:=quota d) (Nat.succ_pos _) h.ready.space.big h.price.scale
    h.price.height h.wide h.ceiling
  have p := h.ceiling
  have m : 0 ≤ (d.m:ℝ) := by linarith only [h.ready.space.big]
  have q := h.covered
  refine ⟨b.1,le_trans ?_ b.2.1,le_trans ?_ b.2.2⟩
  · change 4*(d.m:ℝ)*(1+((Fintype.card (A.FinalFaces sel)+1:ℕ):ℝ)*(4*h.L)) ≤ _
    gcongr
  gcongr

theorem Roster.descend {b : Batch Disk} (seats : Seats Graph)
    (height : ∀ i, b.t i = beacons d i) :
    let m := seats.dock (exact_tree _ _ _ _ h.ready.spans) Cut b
    m.Descending h.core.M h.core.allowance (Fintype.card (A.FinalFaces sel)+1) b.t := by
  intro m
  let u := (2:ℝ)^exponent d.bits (quota d)
  have one : 1 ≤ u := one_le_pow₀ (by norm_num)
  have eq (i : Disk) : b.t i = u^(m.depth i+1) := by
    rw [height,beacons,Rat.cast_pow,Rat.cast_ofNat,pow_mul,h.full.agrees m h.graph h.cut]
  constructor
  · intro i
    rw [eq]
    exact h.spread.2.1.trans (le_self_pow₀ one (Nat.succ_ne_zero _))
  intro a e out step
  have lt : m.depth (m.G.port (opp e)) < m.depth (m.G.port a) := by
    rw [m.depth_eq (m.next_away out step).2,m.depth_eq out]
    exact child_smaller m.tree step
  rw [eq,eq]
  apply (mul_le_mul_of_nonneg_right h.spread.2.2
    (pow_nonneg (zero_le_one.trans one) (m.depth (m.G.port (opp e))+1))).trans
  change u * _ ≤ _
  rw [mul_comm,← pow_succ]
  exact pow_le_pow_right₀ one (Nat.succ_le_succ lt)

end

end VertexDecision.Universal.WideTime
