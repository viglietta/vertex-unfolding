import VertexDecision.TwinUpright
import VertexDecision.TwinRoof
import VertexDecision.FixedStage

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Separation Slice Filter _root_.Topology
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 500000

variable {U K R : Type} {A : Pins U K R} [Fintype R]
    {D : A.Parameters} {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
    {δ : ℝ → ℝ} {w : U → ℝ} {B L M ε ρ t h ν depth d r : ℝ}
    {j : A.Tile} {sel : Nonroot j → Fin 3} {S : A.Design sel}
    {s : Seeds} {h' ν' depth' d' r' : ℝ} {n N : ℕ}

variable (a : D.TwinRoof X pos δ S s h ν depth d r h' ν' depth' d' r' n)

theorem three_bits : SmallRat 2 3 := by simpa using SmallRat.nat 3 (n:=2) (by decide)
theorem four_bits : SmallRat 2 4 := by simpa using SmallRat.nat 4 (n:=2) (by decide)
theorem six_bits : SmallRat 3 6 := by simpa using SmallRat.nat 6 (n:=3) (by decide)

omit [Fintype R] in
theorem twin_regular {α : ℝ} {C E : Frame} (p : 0 < ε) (q : 0 < α)
    (u : SmallRat n ε) (v : SmallRat n α) (k : Twin2 s (41*(n+1)) C.span E.span)
    (h : Agrees s N) (e : 200*(n+1) ≤ N) (old : C.Regular ε α) :
    E.Regular ε α := by
  have eq (G : Frame) : (α*G.length)^2 = α^2 * sq2 G.span := by
    rw [mul_pow, Frame.length,Real.sq_sqrt]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have a : 0 ≤ α*C.length := mul_nonneg q.le (Real.sqrt_nonneg _)
  have b : 0 ≤ α*E.length := mul_nonneg q.le (Real.sqrt_nonneg _)
  have l := pow_lt_pow_left₀ old.1 (by positivity) (by decide : 2 ≠ 0)
  have r := pow_lt_pow_left₀ old.2 a (by decide : 2 ≠ 0)
  rw [eq] at l r
  have z := (Twin.fixed (v.pow 2)).mul k.sq
  have l' := ((Twin.fixed ((SmallRat.two.mul u).pow 2)).lt z h (by omega)).mp l
  have r' := (z.lt (Twin.fixed ((three_bits.mul u).pow 2)) h (by omega)).mp r
  rw [← eq] at l' r'
  exact ⟨lt_of_not_ge (fun t => (not_le_of_gt l') (pow_le_pow_left₀ b t 2)),
    lt_of_not_ge (fun t => (not_le_of_gt r') (pow_le_pow_left₀ (by positivity) t 2))⟩

include a

theorem TwinRoof.span (i : Option A.WallIndex) :
    Twin2 s (41*(n+1)) (D.frame X pos d i).span (D.frame X pos d' i).span := by
  let v := A.plates.mark i
  have b := a.data.twinLow a.view a.base
  exact ((b (A.plates.march v)).sub (b v)).mono (by omega)

theorem TwinRoof.aligned (g : D.Built X pos δ w ε) (ep : SmallRat n ε)
    (k : D.Aligned X pos ε d) (test : Agrees s N) (e : 22000*(n+1) ≤ N) :
    D.Aligned X pos ε d' := by
  have cost := a.data
  refine ⟨fun b => (((a.base b).2.2.add (Twin.one 0)).lt (Twin.fixed cost.height) test
      (by omega)).mp (k.tall b),?_,?_,?_⟩
  · intro x
    exact ((a.view (A.point x)).1.ne (a.view (A.point (A.along x))).1 test (by omega)).mp (k.openX x)
  · exact k.neat.twin (fun b => (a.view b).mono (by omega : n ≤ 20*(n+1)))
      (cost.twinLow a.view a.base) (ep.mono (by omega)) test (by omega)
  · intro i
    exact twin_regular g.positive (g.rates i) ep (cost.rate i) (a.span i) test
      (by omega) (k.speeds i)

theorem TwinRoof.safeWall (g : D.Built X pos δ w ε) (k : D.Aligned X pos ε d')
    (test : Agrees s N) (e : 22000*(n+1) ≤ N)
    (old : ∀ i, WallLine.Safe (D.frame X pos d i) (δ d) (D.rate i) h r ε) :
    ∀ i, WallLine.Safe (D.frame X pos d' i) (δ d') (D.rate i) h' r' ε := by
  intro i
  have f := old i
  have o := Twin.one (s:=s) 0
  have b := Twin.fixed (s:=s) four_bits
  obtain ⟨α,hp,cl,rp,rt⟩ := f.small
  refine ⟨(a.shrink.pos test (by omega)).mp f.hd,
    (a.shrink.le o test (by omega)).mp f.nd,f.pos,f.near,(g.rising k).2 i,k.speeds i,
    ⟨α,(a.high.pos test (by omega)).mp hp,?_,?_,?_⟩,?_⟩
  · exact ((((b.mul (Twin.fixed (a.data.rate i))).mul a.high).lt o test (by omega))).mp cl
  · exact ((Twin.zero 0).le a.curve test (by omega)).mp rp
  · exact (a.curve.le o test (by omega)).mp rt
  · exact ((b.mul a.high).lt (a.span i).1.abs test (by omega)).mp f.bit

end VertexDecision.Cap.Pins.Parameters
