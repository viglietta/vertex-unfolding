import VertexDecision.ClipWidth

noncomputable section
namespace VertexDecision.Cap.Patch.Select
open Flare

structure HeaderLimit {V T P I : Type} {k : ℕ} (v : Header V T P) (q : Recipe V T P I k)
    (p n : ℕ) : Prop where
  origin : ∀ i, SmallRat2 n (cast2 (v.origin i))
  height : SmallRat n (v.H:ℝ)
  lift : SmallRat n (v.h:ℝ)
  factor : SmallRat n (v.ν:ℝ)
  compression : SmallRat n (v.δ:ℝ)
  curve : SmallRat n (v.r:ℝ)
  wall : ∀ b j, let a := v.wall b j
    SmallRat2 n (cast2 a.a) ∧ SmallRat2 n (cast2 a.span) ∧
      SmallRat2 n (cast2 a.speed) ∧ SmallRat n (a.rate:ℝ)
  mouths : ∀ b j i, SmallRat2 n (cast2 (v.mouth b j i).1) ∧ SmallRat n ((v.mouth b j i).2:ℝ)
  mini : ∀ i, SmallRat2 n (cast2 (v.mini q p i))
  uv : ∀ i, SmallRat2 n (cast2 (v.uv q p i))

end VertexDecision.Cap.Patch.Select

namespace VertexDecision.Cap.Pins.Parameters
open Flare Plates Patch Patch.Select Outline WallLine
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R]
    {D : A.Parameters} {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
    {δ : ℝ → ℝ} {h ν depth d r : ℝ}
    {j : A.Tile} {sel : Nonroot j → Fin 3}
    {p n N : ℕ} {o : Ordinary A.WallIndex sel → Bool}
    {q : RecipeAt A sel} {v : HeaderAt A} [DecidableEq (Ordinary A.WallIndex sel)]

theorem Configuration.headerLimit
    (f : D.Configuration X pos δ h ν d r v)
    (a : D.RoofCost X pos δ (compile q p o) h ν depth d r n)
    (e : 1100*(n+1) ≤ N) : HeaderLimit v q p N := by
  have low := a.data.low a.view a.base
  have small : n ≤ N := by omega
  have l (i) : SmallRat2 (20*(n+1)) (cast2 (v.origin i)) := f.origin i ▸ low _
  have h0 : SmallRat n (v.H:ℝ) := by rw [f.height];exact a.data.height
  have h1 : SmallRat n (v.h:ℝ) := by rw [f.hstep];exact a.high
  have h2 : SmallRat n (v.ν:ℝ) := by rw [f.opening];exact a.opening
  have h3 : SmallRat n (v.δ:ℝ) := by rw [f.compression];exact a.shrink
  have h4 : SmallRat n (v.r:ℝ) := by rw [f.curve];exact a.curve
  have mini (i : Side A.Tile) : SmallRat2 (23*(n+1)) (cast2 (v.mini q p i)) := by
    have x : SmallRat2 n (cast2 (q.centers p i.2)) := a.center i.2
    rw [Header.mini,cast2_add,cast2_smul,cast2_sub]
    exact (x.add ((x.sub (l _)).smul h2)).mono (by omega)
  have slot (b m i) : SmallRat2 (512*(n+1)) (cast2 (v.mouth b m i).1) ∧
      SmallRat (22*(n+1)) ((v.mouth b m i).2:ℝ) := by
    obtain ⟨x,y⟩ := f.mouth b m i
    rw [x,show ((v.mouth b m i).2:ℝ) = (v.H:ℝ)-D.edgeZ h r b m i by linarith only [y]]
    exact ⟨a.data.lifted a.view a.base a.high a.curve b m i,
      (h0.sub (a.data.edgeZ a.high a.curve b m i)).mono (by omega)⟩
  refine ⟨fun i => (l i).mono (by omega),h0.mono small,h1.mono small,h2.mono small,
    h3.mono small,h4.mono small,?_,fun b m i => ⟨(slot b m i).1.mono (by omega),
      (slot b m i).2.mono (by omega)⟩,fun i => (mini i).mono (by omega),?_⟩
  · intro b m
    let y := host A.plates.special b m
    let t := A.plates.mark y
    let p := A.plates.ground t
    let C := D.frame X pos d y
    have x := (low (A.plates.march t)).sub (low t)
    have z := (a.view p).sub (low t)
    have rate : SmallRat (300*(n+1)) C.rate :=
      (((x.1.mul z.2).sub (x.2.mul z.1)).div
        (x.sq.mul (a.data.height.sub (a.base p).2.2))).mono (by omega)
    have s : SmallRat2 (41*(n+1)) C.span := x.mono (by omega)
    have speed : SmallRat2 N C.speed :=
      ⟨(rate.mul s.2.neg).mono (by omega),(rate.mul s.1).mono (by omega)⟩
    have rel := f.wall b m
    dsimp only
    rw [rel.start,rel.dist,rel.move,rel.step]
    exact ⟨(low t).mono (by omega),s.mono (by omega),speed,(a.data.rate y).mono small⟩
  have xy (b m i) : SmallRat2 N (cast2 (v.slotXY q p b m i)) := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact (slot b m false).1.mono (by omega)
    · rw [Header.slotXY,Header.notch,cast2_add,cast2_smul,cast2_smul,cast2_add,
        cast2_smul,Rat.cast_inv,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_one]
      exact (((((slot b m false).1.add (slot b m true).1).smul SmallRat.two.inv).smul
        ((SmallRat.one 0).sub h2)).add ((mini _).smul h2)).mono (by omega)
    exact (slot b m true).1.mono (by omega)
  rintro (i|⟨i,(t|m)|m⟩)
  · exact (l i).mono (by omega)
  · exact (mini (i,t)).mono (by omega)
  · exact xy false m i
  exact xy true m i

end VertexDecision.Cap.Pins.Parameters
