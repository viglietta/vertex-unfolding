import VertexDecision.PartialProducts
import VertexDecision.AngleBits
import VertexDecision.RecordGrowth

namespace VertexDecision.DiskSection
open Flare

namespace Angle

def RangeBound {D : Type} [DecidableEq D] (m : ℚ) (u : D → Fin 3 → Tilt.P3) (b : ℕ) : Prop :=
  ∀ [Fintype D], (∀ q ∈ events m u, SmallRat b q) ∧
    ∀ q ∈ samples (events m u), SmallRat b q ∧ ∀ x,
      SmallRat b (score u q x) ∧ ∀ i a,
        SmallRat b (atAngle (u i a) (split (count D) (score u q x)) q) ∧
        SmallRat b (atAngle (u i a) 0 q)

theorem rangeBound {D : Type} [DecidableEq D] {m : ℚ} {u : D → Fin 3 → Tilt.P3} {n b : ℕ}
    (z : SmallRat n m) (v : ∀ i j, SmallRat3 n (Tilt.real3 (u i j)))
    (c : Nat.card D+1 ≤ n) (h : 35*n+42 ≤ b) : RangeBound m u b := by
  intro i
  rw [Nat.card_eq_fintype_card] at c
  refine ⟨fun q g => (events_bits z v c q g).mono (by omega),fun q g =>
    ⟨(sample_bits z v c q g).mono (by omega),fun x =>
      ⟨(score_bits u c q x).mono (by omega),fun l a => ?_⟩⟩⟩
  have e := check_bits z v c q g x l a
  exact ⟨e.1.mono h,e.2.mono h⟩

end Angle

namespace Alg.Data

variable {A B D E F : Type} [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq E]
  (a : Data A B D E F) (vs : List (A ⊕ B))

def Width (b : ℕ) : Prop :=
  Angle.RangeBound a.m (fun d i => a.pos (a.rim d i)) b ∧
    a.printer.PeakBound ∧ 703*(a.printer.limit+16) ≤ b ∧ a.Clearing vs b

theorem Width.mono {a : Data A B D E F} {vs : List (A ⊕ B)} {b c : ℕ}
    (w : a.Width vs b) (h : b ≤ c) : a.Width vs c := by
  refine ⟨?_,w.2.1,w.2.2.1.trans h,fun xs s => (w.2.2.2 xs s).trans
    (Nat.pow_le_pow_right (by decide) h)⟩
  intro f
  have p := @w.1 f
  refine ⟨fun q g => (p.1 q g).mono h,fun q g => ⟨(p.2 q g).1.mono h,fun x =>
    ⟨((p.2 q g).2 x).1.mono h,fun i j => ?_⟩⟩⟩
  have e := ((p.2 q g).2 x).2 i j
  exact ⟨e.1.mono h,e.2.mono h⟩

theorem width {n r v : ℕ} (peak : a.printer.PeakBound)
    (lim : a.printer.limit ≤ armBits n+(r+30)*r)
    (ms : SmallRat n a.m) (raw : ∀ x, SmallRat3 n (embed (a.pos x)))
    (count : Nat.card D+1 ≤ n) (len : (a.names vs).length ≤ v) :
    a.Width vs (703*(diskBits n r*(v*3)+diskBits n r)) := by
  have p : a.printer.limit+16 ≤ diskBits n r := by
    unfold armBits at lim
    unfold diskBits
    omega
  have t : n ≤ 703*diskBits n r := by unfold diskBits; omega
  have q := Nat.mul_le_mul_left 703 p
  have m := a.clearing vs peak (fun x => (raw x).mono t) q len
  rw [mul_add,← mul_assoc]
  exact ⟨Angle.rangeBound ms (fun i j => raw _) count (by unfold diskBits; omega),
    peak,by omega,fun xs h => (m xs h).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

end Alg.Data
end VertexDecision.DiskSection

namespace VertexDecision.Scan
open Flare Cap Cap.Pins Cap.Outline Cap.Plates Cap.Patch DiskSection
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option Elab.async false

variable {U K R : Type} [DecidableEq R] [DecidableEq U] [Fintype R]
    (A : Pins U K R) (es : List K) (all : ∀ i, i ∈ es)
    (r : R ≃ Fin (Fintype.card R)) {j : A.Tile} (sel : Nonroot j → Fin 3)
    (ord : Ordinary A.WallIndex sel → Bool) (G : Links A.Tile (Nonroot j))
    (Y : CoreV (Belt R) A.WallIndex A.Bottom sel → Alg.P) (M t : ℚ) (n : ℕ)

attribute [local instance] diskDE edgeDE
local notation "D" => UnitDisk A.WallIndex sel
local notation "V" => CoreV (Belt R) A.WallIndex A.Bottom sel
local notation "pool" => roofSet A es all r
local notation "key" => outline A es all r
local notation "vs" => Listing.data (coreVertices A es all r sel)

open scoped Classical
attribute [local instance 2000] ordWalls ordDisks

variable [Fintype U] [Fintype K] {task : Prop}
local notation "point" => GridSweep.xyz ∘ Y
local notation "a0" => terminal A es all r sel ord G Y M t n

theorem terminal_width
    (count : Nat.card D + 1 ≤ n)
    (ready : A.ReadyRun task n sel G ord point M t) :
    (a0).Width vs (703*coordinateBudget n (Fintype.card R)) := by
  have h := terminal_peak A es all r sel ord G Y M t n count ready
  obtain ⟨_,_,_,_,price,_⟩ := ready
  have len : ((a0).names vs).length ≤ 6789*Fintype.card R := by
    have f := (A.final_counts sel).1
    rw [Nat.card_eq_fintype_card] at f
    exact ((a0).names_once vs).length_le_card.trans f
  exact (a0).width vs h.1 h.2 price.scale price.positions count len

end VertexDecision.Scan
