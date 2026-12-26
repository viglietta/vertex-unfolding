import VertexDecision.Selected

namespace VertexDecision.Cap.Patch.Select
open Flare

abbrev Point := ℚ × ℚ
noncomputable def cast2 (t : Point) : V2 := ((t.1:ℝ),(t.2:ℝ))

def dot (a b : Point) := a.1*b.1+a.2*b.2
def dist (a b : Point) := dot (b-a) (b-a)
def center (a b c : Point) : Point := (2:ℚ)⁻¹ •
  (c + (a + (dot (b-a) (c-a) / dist a b) • (b-a)))

def balanced (a b c : Point) :=
  if dist a c ≤ dist a b then
    if dist b c ≤ dist a b then center a b c else center b c a
  else if dist b c ≤ dist a c then center c a b else center b c a

def shiftX {m : ℕ} (n : ℕ) (i : Fin m) (p : Point) : Point :=
  (p.1 + (i.val+1:ℚ)/(m+1)*(2^(2*(8*n+5)):ℚ)⁻¹,p.2)

def chooseCenter {m : ℕ} (n : ℕ) (i : Fin m) (a b c : Point) :=
  shiftX (24*(n+1)) i (balanced a b c)

theorem cast_shift {m : ℕ} (n : ℕ) (i : Fin m) (p : Point) :
    cast2 (shiftX n i p) = ((cast2 p).1+offsetX n i,(cast2 p).2) := by
  simp [cast2,shiftX,offsetX,testDepth,Cell.tinyMove]

theorem cast_dist (a b : Point) : (dist a b:ℝ) = sq2 (cast2 b-cast2 a) := by
  simp [cast2,sq2,dot2,dist,dot]

theorem cast_center (a b c : Point) :
    cast2 (center a b c) = Cell.center (cast2 a) (cast2 b) (cast2 c) := by
  ext <;> simp [cast2,center,Cell.center,Cell.shadow,Cell.altitude,dist,dot,sq2,dot2,mul_add]

private theorem back (a b : V2) : sq2 (a-b) = sq2 (b-a) := by
  simp [sq2,dot2];ring

theorem balanced_ok {n : ℕ} (a b c : Point)
    (tri : 0 < Cell.turn (cast2 a) (cast2 b) (cast2 c))
    (ha : SmallRat2 n (cast2 a)) (hb : SmallRat2 n (cast2 b)) (hc : SmallRat2 n (cast2 c)) :
    SmallRat2 (24*(n+1)) (cast2 (balanced a b c)) ∧
      Cell.Balanced (cast2 a) (cast2 b) (cast2 c) (cast2 (balanced a b c)) := by
  have eq (p q r t : Point) : dist p q ≤ dist r t ↔
      sq2 (cast2 q-cast2 p) ≤ sq2 (cast2 t-cast2 r) := by
    rw [← cast_dist,← cast_dist,Rat.cast_le]
  have req := Cell.center_balanced tri
  have second := Cell.center_balanced (show 0 < Cell.turn (cast2 b) (cast2 c) (cast2 a) by
    rwa [← Cell.rotate])
  have third := Cell.center_balanced (show 0 < Cell.turn (cast2 c) (cast2 a) (cast2 b) by
    rwa [Cell.rotate])
  rw [back (cast2 a) (cast2 b),back (cast2 a) (cast2 c)] at second
  rw [back (cast2 a) (cast2 c),back (cast2 b) (cast2 c)] at third
  simp only [balanced,eq]
  split
  · next h =>
    split
    · next g =>
      rw [cast_center]
      exact ⟨Cell.center_cost ha hb hc,req h g⟩
    · next g =>
      rw [cast_center]
      have t := le_of_not_ge g
      exact ⟨Cell.center_cost hb hc ha,(second t (h.trans t)).rotate.rotate⟩
  next h =>
    have t := le_of_not_ge h
    split
    · next g =>
      rw [cast_center]
      exact ⟨Cell.center_cost hc ha hb,(third g t).rotate⟩
    · next g =>
      rw [cast_center]
      have k := le_of_not_ge g
      exact ⟨Cell.center_cost hb hc ha,(second (t.trans k) k).rotate.rotate⟩

end VertexDecision.Cap.Patch.Select
