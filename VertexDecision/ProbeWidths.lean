import VertexDecision.HeaderWidth
import VertexDecision.TrialPeak

noncomputable section
namespace VertexDecision.Cap.Patch.Select
open Flare DiskSection.Alg

def within (n : ℕ) (x : Q) := x.peak ≤ 2^(833*(n+16))

theorem tick_peak {m n i : ℕ} (z : (m+1)^5 ≤ n) (h : i ≤ 4) :
    within n (Meter.tick m i) := by
  have w : Sized 0 (Meter.tick m i) := Sized.one.div (tower_sized _)
  apply w.peak.trans
  apply Nat.pow_le_pow_right (by decide)
  have a := (Meter.tick_ok m i h).2
  omega

theorem Input.scanned.mono {a : Input} {n b m : ℕ} {p : Script} (e : a.scanned p b m)
    (h : b ≤ n) : a.scanned p n m := by
  have k {u v} (q : trialSize b m u v) : trialSize n m u v := fun i l => (q i l).mono h
  exact ⟨k e.1,k e.2.1,k e.2.2.1,k e.2.2.2.1,k e.2.2.2.2.1,k e.2.2.2.2.2.1,
    k e.2.2.2.2.2.2.1,k e.2.2.2.2.2.2.2⟩

theorem candidate_bound {x y : ℚ} {n : ℕ} (a : SmallRat n (x:ℝ)) (b : SmallRat n (y:ℝ))
    (t : Cut) (h : t.n ≤ n) : within n (Meter.candidate x y t) :=
  (Meter.candidate_peak a b h).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by decide)))

structure TraceSize {V T P I J : Type} {k : ℕ} [DecidableEq I]
    (q : Recipe V T P I k) (u v : Header V T P) (fixed : J → Cap.Triangle V T P)
    (p levels : ℕ) (depth : ℚ) (n : ℕ) : Prop where
  index : k ≤ n
  shift : 2*(8*(24*(p+1))+5) ≤ n
  origin : ∀ i, SmallRat2 n (cast2 (q.low i))
  centers : ∀ i, SmallRat2 n (cast2 (q.centers p i))
  initial : HeaderLimit u q p n
  tilted : HeaderLimit v q p n
  before : ∀ i, SmallRat3 n (GridSweep.xyz (u.location q p i))
  after : ∀ i, SmallRat3 n (GridSweep.xyz (v.location q p i))
  compares : ∀ i j, within n (Q.read (u.uv q p i).1 - Q.read (u.uv q p j).1)
  grid : levels ≤ n
  searches : ∀ o s, s.length ≤ q.steps.length → ∀ i,
    let F := q.extract p o
    let B := q.reserved p
    let a := banned F B s (batch F B s)
    let m := B.length+5*s.length+6
    m ≤ n ∧ (∀ y ∈ a, SmallRat n (y:ℝ)) ∧ (F i).scanned ((F i).run a) n m
  heights : ∀ i : Fin levels, within n (Meter.liftZ v i)
  vertices : ∀ o i (t : Fin levels), SmallRat3 n (GridSweep.xyz (v.patch q p o i t).apex)
  planes : ∀ o a i (t : Fin levels) e,
    within n ((v.table q p o fixed levels).test a i t e)
  edges : ∀ o i (t : Fin levels) l j,
    Meter.peaks (Meter.clip (v.patch q p o i t) depth l j) ≤ 2^(833*(n+16))
  result : ∀ o i (t : Fin levels) l j,
    SmallRat3 n (GridSweep.xyz ((v.patch q p o i t).clip depth l j))

end VertexDecision.Cap.Patch.Select

namespace VertexDecision.Cap.Pins.Parameters
open Flare Plates Patch Patch.Select Patch.GridSweep DiskSection.Alg
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
variable {U K R : Type} {A : Pins U K R} [Fintype R]
    {D : A.Parameters} {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
    {δ : ℝ → ℝ} {h ν depth d r : ℝ}
    {j : A.Tile} {sel : Nonroot j → Fin 3}
    {n m N : ℕ} {dep : ℚ}
    {q : RecipeAt A sel} {u v : HeaderAt A} [DecidableEq (Ordinary A.WallIndex sel)]

local notation "p" => 20*(n+1)
local notation "Z" => planBits A sel n
local notation "W" => m + Z

theorem Matches.traceSize
    (k : D.Matches X pos q)
    (low : ∀ i, SmallRat2 p (D.low X pos 0 i))
    (stock : D.StockPlan X pos (cast2 ∘ q.centers p) (compile q p) n)
    (old : D.Configuration X pos δ h ν 0 0 u)
    (new : D.Configuration X pos δ h ν d r v)
    (c0 : ∀ o, D.RoofCost X pos δ (compile q p o) h ν (dep:ℝ) 0 0 W)
    (c1 : ∀ o, D.RoofCost X pos δ (compile q p o) h ν (dep:ℝ) d r W)
    (fixed : Join j A.WallIndex → Cap.Triangle (Belt R) A.Tile A.WallIndex)
    (e : 53000*(W+1) ≤ N) : TraceSize q u v fixed p (A.sizeGrid sel) dep N := by
  let main := fun _ : Ordinary A.WallIndex sel => false
  have limit : W ≤ N := by omega
  have small : p ≤ N := by unfold planBits at e;omega
  have len : (q.reserved p).length + 5*q.steps.length + 6 ≤ N := by
    rw [k.size_reserved,k.length]
    unfold planBits designBits at e
    omega
  have a (i) : SmallRat3 N (xyz (u.location q p i)) := by
    rw [old.location k p main]
    exact ((c0 main).platform i).mono (by omega)
  have b (i) : SmallRat3 N (xyz (v.location q p i)) := by
    rw [new.location k p main]
    exact ((c1 main).platform i).mono (by omega)
  have z := (c1 main).grid.trans limit
  have f (o) := new.sized o k (c1 o) fixed
  have card : 8000*(W+1) ≤ N := by omega
  have idx : Fintype.card A.Tile ≤ N := by rw [k.size_reserved] at len;omega
  have shift : 2*(8*(24*(p+1))+5) ≤ N := by
    have s0 : 2*(8*(24*(20*(n+1)+1))+5) ≤ 11000*(n+1) := by linarith
    exact s0.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_left _ _).trans limit)))
  have bound : 1100*(W+1) ≤ N := by omega
  refine ⟨idx,shift,?_,fun i => (stock.center i).mono (by omega),old.headerLimit (c0 main) bound,
    new.headerLimit (c1 main) bound,a,b,?_,z,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [k.low]
    exact (low i).mono small
  · intro i j
    have s : Sized N (Q.read (u.uv q p i).1-Q.read (u.uv q p j).1) :=
      (Sized.leaf (a i).1).sub (Sized.leaf (a j).1)
    exact s.peak.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl)))
  · intro o s l i F B u m
    obtain ⟨b0,b1,b2⟩ := k.probes low stock o s l i
    exact ⟨show B.length+5*s.length+6 ≤ N by unfold B;omega,
      fun x hx => (b1 x hx).mono (by omega),b2.mono (by omega)⟩
  · intro i
    have c := c1 main
    have H : SmallRat N (v.H:ℝ) := new.height.symm ▸ c.data.height.mono limit
    have g : SmallRat N (v.h:ℝ) := new.hstep.symm ▸ c.high.mono limit
    have w : SmallRat N (v.r:ℝ) := new.curve.symm ▸ c.curve.mono limit
    have top : Sized N (Meter.roofZ v) :=
      (Sized.leaf H).add ((Sized.leaf g).mul (Sized.one.add (Sized.leaf w)))
    have x : Sized N (Meter.liftZ v i) :=
      top.add (((Sized.leaf w).mul ((Meter.count (i.isLt.le.trans z)).add Sized.one)).div
        ((Meter.count z).add Sized.one))
    exact x.peak.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ ((Meter.liftZ_ok v i).2.trans (by decide))))
  · exact fun o i t => ((f o).2.1 i t).mono card
  · intro o a i t h
    exact (test_size (f o) a i t h).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul (show 107 ≤ 833 by decide) (Nat.add_le_add_right card 16)))
  · intro o i t l j
    have w := (f o).1 i
    have g : SmallRat N (v.r:ℝ) := new.curve.symm ▸ (c1 o).curve.mono limit
    have lim : Meter.PatchLimit (v.patch q p o i t) N :=
      ⟨w.1.mono card,w.2.1.mono card,w.2.2.mono card,
        ((f o).2.1 i t).2.2.mono card,g,Script.limit_mono (batch_limit _ _ _ _) len⟩
    exact lim.clip_peak ((c1 o).clip.mono limit) l j
  intro o i t l j
  rw [new.clip k p o i (fun _ => t)]
  exact ((c1 o).real (stock.ready o).2.2 _ _ _).mono e

end VertexDecision.Cap.Pins.Parameters
