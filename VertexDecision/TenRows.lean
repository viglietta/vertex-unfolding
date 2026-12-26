import VertexDecision.TenHands

noncomputable section
namespace VertexDecision.Ten
open Flare Branches
open Narrow (Small signX)

def changedTip : V2 := (31249/6250,1/100)

structure FreeRow (a : ℕ → Turn) (f : ℕ → Bool) (S : ℕ → Set V2)
    (m : ℕ) (L r : ℝ) : Prop where
  pos : 0 < r
  cap : r ≤ 1/20000
  scale : 574/1000 ≤ L*r
  pins : ∀ i, i ≤ m+2 →
    Pin (angles r m i).1 (angles r m i).2.1 (angles r m i).2.2 (f i) (a i)
  boxes : ∀ i, i ≤ m+3 → Contains (S i)
  tips : ∀ i, i ≤ m → Narrow.tipCorner ∈ S i
  changed : changedTip ∈ S (m+1)
  ends : ∀ i, i ≤ m → 0 ∈ S (i+2) ∧ Narrow.d ∈ S (i+2) ∧ Narrow.w ∈ S (i+2)
  terminal : 0 ∈ S (m+3) ∧ d0 r ∈ S (m+3) ∧ w0 ∈ S (m+3)
  apart : ∀ i, i ≤ m+1 → Apart (anchor r m i) (anchor r m (i+1))
    (a i) (a (i+1)) (f i) (f (i+1)) (S i) (S (i+2))

variable {a b : ℕ → Turn} {f g : ℕ → Bool} {S T : ℕ → Set V2}
    {m : ℕ} {L r q : ℝ}

theorem FreeRow.direct (row : FreeRow a f S m L r) : ∀ i, i ≤ m+2 → f i = false := by
  have c (i) (hi : i ≤ m+2) :=
    (pin_angles (slopes row.pos row.cap m i) (row.pins i hi)).1
  have d (i) (hi : i ≤ m+1) :=
    hands (anchor_base row.pos row.cap m i) (anchor_base row.pos row.cap m (i+1))
      (c i (by omega)) (c (i+1) (by omega))
      (row.boxes i (by omega)) (row.boxes (i+2) (by omega)) (row.apart i hi)
  intro i e
  by_cases h : i ≤ m+1
  · exact (d i h).1
  have k : i=m+2 := by omega
  rw [k]
  exact (d (m+1) le_rfl).2

theorem FreeRow.small (row : FreeRow a f S m L r) (i : ℕ) (hi : i ≤ m+2) :
    Small (a i) ∧ (a i).s ≤ (angles r m i).1 + 15/10000 :=
  (pin_angles (slopes row.pos row.cap m i) (row.pins i hi)).2 (row.direct i hi)

theorem FreeRow.early (row : FreeRow a f S m L r) (i : ℕ) (hi : i ≤ m) :
    Narrow.Separated
      (forward (anchor r m (i+1)) false (a (i+1))
        (forward (anchor r m i) false (a i) Narrow.tipCorner)) := by
  have apart := row.apart i (by omega)
  rw [row.direct i (by omega),row.direct (i+1) (by omega)] at apart
  obtain ⟨n,c,nz,l,h⟩ := apart
  have u := h _ (row.tips i hi)
  obtain ⟨x,y,z⟩ := row.ends i hi
  have v : 0 ≤ c := by simpa [dot2] using l _ x
  exact ⟨n,nz,v.trans u,(l _ y).trans u,(l _ z).trans u⟩

theorem FreeRow.front (row : FreeRow a f S m L r) : Narrow.Row a m := by
  apply Narrow.geometric_row
  · intro i hi
    exact (row.small i (by omega)).1
  intro i hi
  have eq : forward (anchor r m (i+1)) false (a (i+1))
      (forward (anchor r m i) false (a i) Narrow.tipCorner) =
      Narrow.tip (a i) (a (i+1)) := by
    have u : anchor r m i = (3,3/500) := by unfold anchor; split_ifs <;> first | rfl | omega
    have v : anchor r m (i+1) = (3,3/500) := by unfold anchor; split_ifs <;> first | rfl | omega
    rw [u,v]
    apply Prod.ext <;> norm_num [Narrow.tip,forward,Narrow.tipCorner,signX,Turn.act] <;> ring
  rw [← eq]
  exact row.early i hi.le

theorem FreeRow.penultimate (row : FreeRow a f S m L r) :
    Narrow.Separated (penTip (a m) (a (m+1))) := by
  have eq : forward (anchor r m (m+1)) false (a (m+1))
      (forward (anchor r m m) false (a m) Narrow.tipCorner) =
      penTip (a m) (a (m+1)) := by
    apply Prod.ext <;> norm_num [penTip,anchor,forward,Narrow.tipCorner,signX,Turn.act] <;> ring
  rw [← eq]
  exact row.early m le_rfl

theorem FreeRow.final (row : FreeRow a f S m L r) :
    EndSeparated r (endTip r (a (m+1)) (a (m+2))) := by
  have apart := row.apart (m+1) le_rfl
  rw [row.direct (m+1) (by omega),row.direct (m+2) le_rfl] at apart
  obtain ⟨n,c,nz,l,h⟩ := apart
  have u := h _ row.changed
  have eq : forward (anchor r m (m+2)) false (a (m+2))
      (forward (anchor r m (m+1)) false (a (m+1)) changedTip) =
      endTip r (a (m+1)) (a (m+2)) := by
    apply Prod.ext <;> norm_num [endTip,anchor,forward,changedTip,signX,Turn.act] <;> ring
  rw [eq] at u
  obtain ⟨x,y,z⟩ := row.terminal
  have v : 0 ≤ c := by simpa [dot2] using l _ x
  exact ⟨n,nz,v.trans u,(l _ y).trans u,(l _ z).trans u⟩

theorem FreeRow.series (row : FreeRow a f S m L r) : Series a m L r := by
  refine ⟨row.pos,row.cap,row.scale,row.front,(row.small (m+1) (by omega)).1,
    (row.small (m+2) le_rfl).1,?_,row.penultimate,row.final⟩
  have b := (row.small (m+2) le_rfl).2
  simp [angles] at b
  linarith only [b,row.cap]

theorem two_rows (left : FreeRow a f S m L r) (right : FreeRow b g T m L q)
    (big : 10000 ≤ L) {t : Turn} (coarse : 99/100 ≤ t.c)
    {flip : Bool} (h : receive L r q flip (a (m+2)) (b (m+2)) t) :
    (∀ i, i ≤ m+2 → f i = false ∧ g i = false) ∧
    flip = false ∧ ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      9 * |(t.c-1)*x + t.s*y| < (1/2 : ℝ) ^ (2 ^ (m+3) : ℕ) :=
  ⟨fun i hi => ⟨left.direct i hi,right.direct i hi⟩,transmit left.series right.series big coarse h⟩

end VertexDecision.Ten
