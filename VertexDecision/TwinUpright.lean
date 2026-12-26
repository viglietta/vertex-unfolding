import VertexDecision.TwinStrict
import VertexDecision.TwinSides
import VertexDecision.TwinTilt
import VertexDecision.TwinWall

noncomputable section
namespace VertexDecision.Cap
open Flare Plane Cell Slice
open scoped Classical
set_option synthInstance.maxSize 16384

variable {s : Seeds} {n N : ℕ}

theorem Blocks.CleanPlan.twin {Z F V W : Type} [Finite Z] {A : Blocks Z F V W}
    {X Y : V → V2} (a : A.CleanPlan X) (t : ∀ i, Twin2 s n (X i) (Y i))
    (h : Agrees s N) (e : 1000*(n+1) ≤ N) : A.CleanPlan Y := by
  have p (z) : Twin2 s n (A.Located X z) (A.Located Y z) := t _
  refine ⟨fun z w b c d => (((p z).turn (p _) (p w)).pos h (by omega)).mp
    (a.1 z w b c d),?_⟩
  intro i j ne
  rcases a.2 i j ne with u|⟨v,k,l,r⟩
  · exact Or.inl u
  have u : Strict (A.Located X) {z | A.block z = i} {z | A.block z = j} :=
    ⟨v,k,fun z b => sub_pos.mp (l z b),fun z b => sub_neg.mp (r z b)⟩
  obtain ⟨v',k',l',r'⟩ := u.twin p h e
  exact Or.inr ⟨v',k',fun z b => sub_pos.mpr (l' z b),fun z b => sub_neg.mpr (r' z b)⟩

namespace Pins
open Plates WallLine Tilt

variable {U K R : Type} {A : Pins U K R}
    {X Y : A.Bottom → V2} {w : U → ℝ} {ε : ℝ}

theorem Drawing.twin [Fintype R] (a : A.Drawing X) (t : ∀ i, Twin2 s n (X i) (Y i))
    (h : Agrees s N) (e : 1000*(n+1) ≤ N) : A.Drawing Y := by
  refine ⟨fun x y b c k => (((t _).turn (t _) (t _)).pos h (by omega)).mp
    (a.side x y b c k),?_⟩
  intro u v ne
  have p : Sides.Split (A.plates.uses u) (A.plates.uses v) X := a.separate u v ne
  exact p.transfer t (h.mono e)

theorem Neat.twin [Fintype R] {P Q : Belt R → V2} (a : A.Neat X P ε)
    (t : ∀ i, Twin2 s n (X i) (Y i)) (b : ∀ i, Twin2 s n (P i) (Q i))
    (ep : SmallRat n ε) (h : Agrees s N) (e : 1000*(n+1) ≤ N) : A.Neat Y Q ε := by
  refine ⟨a.blocks.twin b h e,?_,?_,?_⟩
  · intro z x y
    exact (((t x).turn (b _) (b _)).pos h (by omega)).mp (a.around z x y)
  · intro x
    have u := (t (A.point x)).1
    have v := (t (A.point (A.along x))).1
    have j (i : Fin 4) := ((b (x,i)).1.sub u).div (v.sub u)
    obtain ⟨p,q,r⟩ := a.trim x
    exact ⟨((j 0).pos h (by omega)).mp p, ((j 0).lt (j 1) h (by omega)).mp q,
      ((j 1).lt (Twin.one 0) h (by omega)).mp r⟩
  · intro v
    exact (((b v).sub (t _)).sq.lt ((Twin.fixed ep).pow 2) h (by omega)).mp (a.near v)

variable [Fintype K] [Fintype R] [Fintype U] {C M : R → P2} {F : U → P2}
  {task : Prop} {m : ℕ} {d d' : ℝ}

theorem PricedData.stand (a : A.PricedData task m C M F w)
    (u : A.Upright (A.view M F d) (A.solid M F d) (scale d) w)
    (p : 0 < d') (q : ∀ i, Twin2 s n (A.view M F d i) (A.view M F d' i))
    (t : ∀ i, Twin3 s n (A.solid M F d i) (A.solid M F d' i))
    (h : Agrees s N) (e : 1000*(n+m+1) ≤ N) :
    A.Upright (A.view M F d') (A.solid M F d') (scale d') w := by
  refine ⟨u.toDrawing.twin q h (by omega),Tilt.pos p,fun _ => ⟨rfl,rfl⟩,A.solid_flat M F d',
    fun j => ⟨(u.width j).1,A.solid_width M F d' j a.upright.drawing (a.wide j)⟩,?_⟩
  intro x j i
  have z (b) : Twin2 s n (Separation.xy (A.solid M F d b)) (Separation.xy (A.solid M F d' b)) :=
    ⟨(t b).1,(t b).2.1⟩
  exact (((z _).sub (z _)).sq.lt ((Twin.fixed (a.width j)).pow 2) h (by omega)).mp
    (u.short x j i)

end Pins
end VertexDecision.Cap
