import VertexDecision.UniversalSupplyBarAct

noncomputable section
namespace VertexDecision.Universal.Supply.Bank
open Flare Branches Trace.Build
open VertexDecision.Universal.Lattice (unit rate At)
open VertexDecision.Universal.Distance (barMark shiftMotion shift_motion Attached)
open SocketBlock (Piece)

variable {u : ℤ} {h : 0 < u} {p : XY} {x d o l r : V2} {long : Bool} {a : Turn}

def site (u : ℤ) (p : XY) (l : V2) := realPt p + unit u • l

def climb (l r : V2) : V2 := (r.1-l.1,100+(r.2-l.2))

theorem tile_at (u : ℤ) (p : XY) (l r : V2) (b : Bool) (w : XY) :
    (shiftMotion u (if b then r else l)).go
      (realPt (Bar.point (Bar.scale (u^4)) (SocketBlock.center (Bar.scale (u^4)) p b) w)) =
    site u p l + unit u • ((if b then climb l r else 0) + Bar.localPoint w) := by
  rw [translate]
  cases b <;> ext <;> simp [Bar.point,SocketBlock.center,Bar.scale,Bar.localPoint,realPt,
    Lattice.unit_eq,site,climb] <;> ring

theorem hit (e : a.act (input u long) = climb l r) (j : Piece)
    {y : V2} (v : y ∈ placed (model u (site u p l) l r (climb l r) a j)
      ((SocketBlock.board (barMark h long) p).corners j)) :
    ∃ x ∈ shapes (climb l r) j, y = site u p l + unit u • x := by
  obtain ⟨w,k,rfl⟩ := v
  cases j with
  | rack b i =>
    obtain ⟨q,g,rfl⟩ := List.mem_map.mp k
    exact ⟨_,⟨q,g,rfl⟩,tile_at u p l r b q⟩
  | stick => exact stick_hit h e w k
  | cap => exact cap_hit u w k

theorem split_image {A B X Y : Set V2} (h : 0 < u) (sep : Split A B)
    (a : ∀ y ∈ X, ∃ x ∈ A, y = o + unit u • x)
    (b : ∀ y ∈ Y, ∃ x ∈ B, y = o + unit u • x) :
    Disjoint (interior (convexHull ℝ X)) (interior (convexHull ℝ Y)) := by
  rw [separation_iff]
  obtain ⟨n,v,ne,f,g⟩ := sep
  have q (x : V2) : dot2 n (o + unit u • x) = dot2 n o + unit u * dot2 n x := by
    simp [dot2]
    ring
  refine .inr (.inr ⟨n,dot2 n o + unit u*v,ne,?_,?_⟩)
  · intro y k
    obtain ⟨x,c,rfl⟩ := a y k
    rw [q]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (f x c) (Lattice.unit_pos h).le)
  intro y k
  obtain ⟨x,c,rfl⟩ := b y k
  rw [q]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (g x c) (Lattice.unit_pos h).le)

theorem fixed (h : 0 < u) (p : XY) (t : Proper (climb l r))
    (e : a.act (input u long) = climb l r) :
    (SocketBlock.board (barMark h long) p).rigid (model u (site u p l) l r (climb l r) a) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k hk
    rcases SocketBlock.classify _ _ hk with rfl|rfl|⟨b,i,_,rfl⟩
    · change (shiftMotion u l).go (realPt p) =
        (turn (site u p l) a).go (realPt 0)
      rw [translate]
      simp [turn,Motion.go,Lock.Plate.world,Lock.place,realPt,site]
    · change (turn (site u p l) a).go (realPt (barMark h long).tip) =
        (cap u (site u p l) (climb l r)).go (realPt 0)
      rw [turn_at (goal h long),e]
      simp [cap,Motion.go,Lock.Plate.world,Lock.place,realPt]
    rfl
  · intro i j ne
    exact split_image h (cover t i j ne) (fun _ v => hit e i v) (fun _ v => hit e j v)
  intro w k
  simp only [SocketBlock.board,List.mem_append,List.mem_map] at k
  rcases k with ⟨i,_,rfl⟩|⟨i,_,rfl⟩ <;> exact ⟨rfl,rfl⟩

theorem installed (h : 0 < u) (p : XY) (t : Proper (climb l r))
    (e : a.act (input u long) = climb l r) :
    ∃ M, (SocketBlock.board (barMark h long) p).rigid M ∧
      Attached u (SocketBlock.packet u h long p) M l r := by
  refine ⟨_,fixed h p t e,?_,?_⟩
  · intro i k
    obtain rfl := List.mem_singleton.mp k
    exact shift_motion h _
  intro i k
  obtain rfl := List.mem_singleton.mp k
  exact shift_motion h _

end VertexDecision.Universal.Supply.Bank
