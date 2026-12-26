import VertexDecision.TwinStaged

noncomputable section
namespace VertexDecision
open Flare Cap.Patch

variable {s : Seeds} {n N : ℕ} {a b c d e a' b' c' d' e' : V3}

theorem Twin3.plane (p : Twin3 s n a a') (q : Twin3 s n b b')
    (u : Twin3 s n c c') (z : Twin3 s n d d') :
    Twin s (54*n+35) ((Cap.Patch.plane a b c).atPt d) ((Cap.Patch.plane a' b' c').atPt d') := by
  have v := q.sub p
  have w := u.sub p
  have x := (v.2.1.mul w.2.2).sub (v.2.2.mul w.2.1)
  have y := (v.2.2.mul w.1).sub (v.1.mul w.2.2)
  have t := (v.1.mul w.2.1).sub (v.2.1.mul w.1)
  have h := (((x.mul p.1).add (y.mul p.2.1)).add (t.mul p.2.2)).neg
  exact ((((x.mul z.1).add (y.mul z.2.1)).add (t.mul z.2.2)).add h).mono (by omega)

theorem Twin3.coord (p : Twin3 s n a a') (q : Twin3 s n b b')
    (u : Twin3 s n c c') (z : Twin3 s n d d') (w : Twin3 s n e e') :
    Twin s (108*n+70) ((Cap.Patch.coord a b c d).atPt e) ((Cap.Patch.coord a' b' c' d').atPt e') := by
  rw [Cap.Patch.coord,Cap.Patch.coord,ratio_eval,ratio_eval]
  exact ((q.plane u z w).div (q.plane u z p)).mono (by omega)

structure TwinFrame (s : Seeds) (n : ℕ) (f g : Frame) : Prop where
  first : Twin3 s n f.A g.A
  second : Twin3 s n f.B g.B
  third : Twin3 s n f.C g.C
  top : Twin3 s n f.D g.D

theorem TwinFrame.skew {f f' g g' : Frame} (u : TwinFrame s n f f') (v : TwinFrame s n g g')
    (h : Agrees s N) (e : 108*n+71 ≤ N) (k : Skew f g) : Skew f' g' := by
  intro i
  have l := k i
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
  · exact ((u.second.coord u.third u.top u.first v.top).ne
      (Twin.zero 0) h (by omega)).mp l
  · exact ((u.third.coord u.top u.first u.second v.top).ne
      (Twin.zero 0) h (by omega)).mp l
  exact ((u.first.coord u.second u.third u.top v.top).ne
    (Twin.zero 0) h (by omega)).mp l

end VertexDecision


namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology

open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] (D : A.Parameters)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
variable {j : A.Tile} {sel : Nonroot j → Fin 3}

variable {D X pos} {S : A.Design sel} {δ : ℝ → ℝ} {w : U → ℝ} {ε h ν depth d r : ℝ}

variable {x : A.Tile → V2} {η : ℝ}

variable {n m : ℕ} {τ : A.Lift sel}

variable {s : Seeds} {h' ν' depth' d' r' : ℝ}

variable (a : D.TwinRoof X pos δ S s h ν depth d r h' ν' depth' d' r' n)
variable (agree : Agrees s (3000000*(n+1)))
include a

variable (small : ∀ i, Small (D.rate i) h r) (pr : 0 < r)
variable (o : A.plan.Overlay A.plates.special (D.low X pos d) (D.centers X pos S ν d)
  (D.lifted X pos h r d) (D.dips X pos S h ν d r) (δ d) (D.platform X pos δ S h ν d r))
variable (small' : ∀ i, Small (D.rate i) h' r') (pr' : 0 < r')
variable (o' : A.plan.Overlay A.plates.special (D.low X pos d') (D.centers X pos S ν' d')
  (D.lifted X pos h' r' d') (D.dips X pos S h' ν' d' r') (δ d') (D.platform X pos δ S h' ν' d' r'))

theorem TwinRoof.frame (c : Ordinary A.WallIndex sel) (i : Fin (A.sizeGrid sel)) :
    TwinFrame s (8000*(n+1)) (deckFrame small pr o c i) (deckFrame small' pr' o' c i) := by
  let L := A.plan.arranged A.plates.special sel S.order
  have integer (l : ℕ) (p : l ≤ A.sizeGrid sel) : Twin s n (l:ℝ) (l:ℝ) :=
    .fixed ((SmallRat.count l).mono (p.trans a.grid))
  have z : Twin s (1100*(n+1)) (D.upperLine h r + nudgeHeight i r)
      (D.upperLine h' r' + nudgeHeight i r') :=
    (((Twin.fixed a.data.height).add (a.high.mul ((Twin.one 0).add a.curve))).add
      ((a.curve.mul ((integer i.val i.isLt.le).add (Twin.one 0))).div
        ((integer _ le_rfl).add (Twin.one 0)))).mono (by omega)
  have u := a.platform (.inr (L c).a)
  have v := a.platform (.inr (L c).b)
  have w := a.platform (L c).c
  have g := twinMix (twinMix u v (.fixed (a.cuts c).side)) w (.fixed (a.cuts c).toward)
  exact ⟨u.mono (by omega),v.mono (by omega),w.mono (by omega),
    g.1.mono (by omega),g.2.1.mono (by omega),z.mono (by omega)⟩

end VertexDecision.Cap.Pins.Parameters
