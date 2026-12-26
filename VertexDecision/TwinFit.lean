import VertexDecision.TwinAligned

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 500000

variable {U K R : Type} {A : Pins U K R} [Fintype R]
    {D : A.Parameters} {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
    {δ : ℝ → ℝ} {w : U → ℝ} {B L M ε ρ t h ν depth d r : ℝ}
    {j : A.Tile} {sel : Nonroot j → Fin 3} {S : A.Design sel}
    {s : Seeds} {h' ν' depth' d' r' : ℝ} {n N : ℕ}

variable (a : D.TwinRoof X pos δ S s h ν depth d r h' ν' depth' d' r' n)

include a

theorem TwinRoof.post (j : Option A.WallIndex) (b i : Bool) :
    Twin3 s (520*(n+1)) (D.post X pos δ h r d j b i) (D.post X pos δ h' r' d' j b i) := by
  let y := A.plates.mark j
  have l := a.data.twinLow a.view a.base
  have p := a.base (A.plates.ground y)
  have u := a.view (A.plates.ground y)
  have t := twinSlot (.fixed (a.data.rate j)) a.high a.curve b i
  have f := twinFitted (l y) (l (A.plates.march y)) u (.fixed a.data.height) p.2.2 t
  exact ⟨f.1.mono (by omega),(a.shrink.mul f.2).mono (by omega),
    ((Twin.fixed a.data.height).sub t.2).mono (by omega)⟩

theorem TwinRoof.fit (b : D.Fits X pos δ w ρ h r d)
    (width : ∀ i, SmallRat n (w i)) (c : SmallRat n ρ)
    (test : Agrees s N) (e : 22000*(n+1) ≤ N) :
    D.Fits X pos δ w ρ h' r' d' := by
  intro j u m i l o k
  have t := ((width u).sub (six_bits.mul c)).pow 2
  exact (((a.post j i l).sub (a.post j o k)).sq.lt (Twin.fixed t) test (by omega)).mp
    (b j u m i l o k)

theorem TwinRoof.range (b : Range A (X d) (pos d) D.H L) (c : SmallRat n L)
    (test : Agrees s N) (e : 22000*(n+1) ≤ N) :
    Range A (X d') (pos d') D.H L := by
  refine ⟨b.1,?_⟩
  intro v
  obtain ⟨⟨x,y⟩,⟨k,l⟩,m⟩ := b.2 v
  have p := a.view v
  have q := a.base v
  have z := Twin.fixed (s:=s) (c.sub four_bits)
  have u := Twin.fixed (s:=s) c
  exact ⟨⟨(p.1.abs.lt z test (by omega)).mp x,(p.2.abs.lt z test (by omega)).mp y⟩,
    ⟨(q.1.abs.lt u test (by omega)).mp k,(q.2.1.abs.lt u test (by omega)).mp l⟩,
    (q.2.2.abs.lt u test (by omega)).mp m⟩

theorem TwinRoof.tall (b : 4*(B+1) ≤ D.H-(pos d (A.point A.root)).2.2) (c : SmallRat n B)
    (test : Agrees s N) (e : 22000*(n+1) ≤ N) :
    4*(B+1) ≤ D.H-(pos d' (A.point A.root)).2.2 := by
  have L := Twin.fixed (s:=s) (four_bits.mul (c.add (SmallRat.one 0)))
  have R := (Twin.fixed a.data.height).sub (a.base (A.point A.root)).2.2
  exact (L.le R test (by omega)).mp b

end VertexDecision.Cap.Pins.Parameters
