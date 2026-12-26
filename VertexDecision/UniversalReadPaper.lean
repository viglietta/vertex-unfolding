import VertexDecision.UniversalRead
import VertexDecision.Paper

noncomputable section
namespace VertexDecision.Ten.World
open Flare Branches Cap

variable {S T : Set V2} {U K R : Type} {A : Pins U K R}
  {C g : R → V2} {k : ℝ} {X Y : Pose}

structure Plate (A : Pins U K R) (C : R → V2) (k : ℝ) where
  id : U
  corners : Set V2
  loc : V2 → R
  owner : ∀ z ∈ corners, A.owner (loc z) = id
  origin : 0 ∈ corners
  axis : ∃ x ∈ corners, ∃ y ∈ corners, Lock.det x y ≠ 0
  metric : ∀ x ∈ corners, ∀ y ∈ corners, k^2 * sq2 (C (loc x) - C (loc y)) = sq2 (x-y)

namespace Plate
variable {a b : Plate A C k}

def Fits (a : Plate A C k) (g : R → V2) (X : Pose) :=
  ∀ z ∈ a.corners, X.view z = k • g (a.loc z)

def face (a : Plate A C k) := convexHull ℝ a.corners

theorem orient (a : Plate A C k) (h : A.Copy C g) : ∃ X, a.Fits g X := by
  let f (z : V2) := k • g (a.loc z)
  have rigid : Lock.Rigid a.corners f := by
    intro x hx y hy
    calc
      _ = k^2 * sq2 (g (a.loc x) - g (a.loc y)) := by simp [f,sq2,dot2]; ring
      _ = _ := by rw [h.rigid _ _ ((a.owner x hx).trans (a.owner y hy).symm),a.metric x hx y hy]
  obtain ⟨x,hx,y,hy,d⟩ := a.axis
  obtain ⟨u,v,ax,t⟩ := Lock.orientation rigid a.origin hx hy d
  exact ⟨⟨f 0,u,v,ax⟩,fun z hz => (t z hz).symm⟩

def pts (u : U) (g : R → V2) := {z | ∃ x, A.owner x = u ∧ g x = z}

theorem Fits.member (_h : a.Fits g X) {z : V2} (hz : z ∈ a.corners) :
    g (a.loc z) ∈ pts (A:=A) a.id g := ⟨_,a.owner _ hz,rfl⟩

private theorem scaled (z n : V2) : dot2 n (k • z) = k * dot2 n z := by simp [dot2]; ring

theorem Fits.nonflat (h : a.Fits g X) : ¬Flat (pts (A:=A) a.id g) := by
  rintro ⟨n,t,nz,p⟩
  have d (z : V2) (hz : z ∈ a.corners) : dot2 (X.dual n) z = 0 := by
    have u : dot2 n (X.view z) = k*t := by rw [h z hz,scaled,p _ (h.member hz)]
    have v : dot2 n X.org = k*t := by
      rw [← X.origin,h 0 a.origin,scaled,p _ (h.member a.origin)]
    rw [X.height,v] at u
    linarith
  obtain ⟨x,hx,y,hy,e⟩ := a.axis
  have l := d x hx
  have r := d y hy
  simp only [dot2] at l r
  apply X.dual_ne nz
  apply Prod.ext
  · apply (mul_eq_zero.mp (show Lock.det x y * (X.dual n).1 = 0 by
      unfold Lock.det; linear_combination y.2*l-x.2*r)).resolve_left e
  apply (mul_eq_zero.mp (show Lock.det x y * (X.dual n).2 = 0 by
    unfold Lock.det; linear_combination x.1*r-y.1*l)).resolve_left e

private theorem lin (n : V2) : IsLinearMap ℝ (dot2 n) := by
  constructor <;> intros <;> simp [dot2] <;> ring

theorem clear (hk : 0 < k) (h : A.Copy C g) (ne : a.id ≠ b.id)
    (i : a.Fits g X) (j : b.Fits g Y) : Clear X Y a.face b.face := by
  have e : VertexDecision.Apart (pts (A:=A) a.id g) (pts (A:=A) b.id g) :=
    (separation_iff _ _).mp (h.apart _ _ ne)
  obtain ⟨n,t,nz,l,r⟩ := (e.resolve_left i.nonflat).resolve_left j.nonflat
  have low (z : V2) (hz : z ∈ a.corners) : dot2 (X.dual n) z ≤ k*t-dot2 n X.org := by
    have bnd := mul_le_mul_of_nonneg_left (l _ (i.member hz)) hk.le
    rw [← scaled,← i z hz,X.height] at bnd
    linarith only [bnd]
  have high (z : V2) (hz : z ∈ b.corners) : k*t-dot2 n Y.org ≤ dot2 (Y.dual n) z := by
    have bnd := mul_le_mul_of_nonneg_left (r _ (j.member hz)) hk.le
    rw [← scaled,← j z hz,Y.height] at bnd
    linarith only [bnd]
  refine ⟨n,k*t,nz,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    have c : a.face ⊆ {p | dot2 (X.dual n) p ≤ k*t-dot2 n X.org} :=
      convexHull_min (fun y hy => low y hy) (convex_halfSpace_le (lin _) _)
    rw [X.height]
    linarith only [show dot2 (X.dual n) z ≤ k*t-dot2 n X.org from c hz]
  rintro _ ⟨z,hz,rfl⟩
  have c : b.face ⊆ {p | k*t-dot2 n Y.org ≤ dot2 (Y.dual n) p} :=
    convexHull_min (fun y hy => high y hy) (convex_halfSpace_ge (lin _) _)
  rw [Y.height]
  linarith only [show k*t-dot2 n Y.org ≤ dot2 (Y.dual n) z from c hz]

def Bond (a b : Plate A C k) (q : V2) : Prop :=
  q ∈ a.corners ∧ ∃ i : K,
    (a.loc q = A.pin (.inl i) ∧ b.loc 0 = A.pin (.inr i)) ∨
    (a.loc q = A.pin (.inr i) ∧ b.loc 0 = A.pin (.inl i))

theorem Bond.matching {q : V2} (l : a.Bond b q) (h : A.Copy C g)
    (i : a.Fits g X) (j : b.Fits g Y) : X.view q = Y.view 0 := by
  obtain ⟨hq,t,p⟩ := l
  rw [i q hq,j 0 b.origin]
  rcases p with ⟨u,v⟩ | ⟨u,v⟩ <;> rw [u,v,h.pin t]

end Plate

variable {D : ℕ → Plate A C k} {m : ℕ} {L r : ℝ}

structure Chain (D : ℕ → Plate A C k) (m : ℕ) (L r : ℝ) : Prop where
  positive : 0 < k
  pattern : Pattern (fun i => (D i).face) m L r
  labels : ∀ i j, i < j → j ≤ m+3 → (D i).id ≠ (D j).id
  pins : ∀ i, i ≤ m+2 → (D i).Bond (D (i+1)) (anchor r m i)

theorem Chain.place (c : Chain D m L r) (h : A.Copy C g) {P : ℕ → Pose}
    (fit : ∀ i, (D i).Fits g (P i)) :
    Placed (fun i => (D i).face) m r P := by
  refine ⟨fun i hi => (c.pins i hi).matching h (fit i) (fit (i+1)),?_,?_⟩
  · intro i hi
    exact Plate.clear c.positive h (c.labels i (i+1) (by omega) (by omega)).symm
      (fit (i+1)) (fit i)
  intro i hi
  exact Plate.clear c.positive h (c.labels i (i+2) (by omega) (by omega)).symm
    (fit (i+2)) (fit i)

theorem Chain.read (c : Chain D m L r) (h : A.Copy C g) :
    ∃ (P : ℕ → Pose) (a : ℕ → Turn), (∀ i, (D i).Fits g (P i)) ∧
      FreeRow a (fun _ => false) (fun i => (D i).face) m L r ∧
      ∀ i, i ≤ m+2 → ∀ z, (P i).view z =
        (P (i+1)).view (forward (anchor r m i) false (a i) z) := by
  choose P fit using fun i => (D i).orient h
  obtain ⟨a,row,eq⟩ := (c.place h fit).read c.pattern
  exact ⟨P,a,fit,row,eq⟩

end VertexDecision.Ten.World
