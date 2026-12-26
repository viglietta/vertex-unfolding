import VertexDecision.RateWidth
import VertexDecision.LayoutClock

namespace VertexDecision
open DiskSection.Alg

theorem sized_neg {n : ℕ} {x : Q} (p : Sized n x) : Sized n (Scan.negateQ x) := by
  have h : x.cost*(n+16) ≤ (x.cost+1)*(n+16) := Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨?_,Dyadic.widen p.peak h⟩
  change SmallRat _ ((-x.val:ℚ):ℝ)
  rw [Rat.cast_neg]
  exact p.1.neg.mono h

theorem sized_le {n m : ℕ} {x : Q} (p : Sized n x) (h : x.cost ≤ m) :
    x.peak ≤ 2^(m*(n+16)) :=
  Dyadic.widen p.peak (Nat.mul_le_mul_right _ h)

namespace Dyadic.Layout
open Cap Cap.Plates

variable {R : Type} {m b n : ℕ} {g : Layout R m}

theorem lowClock_peak (x : ∀ i, SmallRat2 b (realPair (g.xy i)))
    (z : ∀ i, SmallRat b (g.z i:ℝ)) {H l : ℚ} (v : SmallRat b (H:ℝ))
    (q : SmallRat b (l:ℝ)) {t : Belt R → ℚ × ℚ} (e : ∀ u, SmallRat2 b (realPair (t u)))
    (u : Belt R) :
    let y := g.lowClock H l t u
    max y.1.peak y.2.peak ≤ 2^(50*(b+16)) := by
  have hx (i) := Sized.leaf (r:=(g.xy i).1) (x i).1
  have hy (i) := Sized.leaf (r:=(g.xy i).2) (x i).2
  have hz (i) := Sized.leaf (z i)
  have xt := Sized.leaf (r:=(t u).1) (e u).1
  have unit (c : ℚ) : (Q.read c).cost ≤ 50 := Nat.le_of_ble_eq_true rfl
  simp only [lowClock]
  split
  · let j := g.along u.1
    have d := (hx j).sub (hx u.1)
    have s := (xt.sub (hx u.1)).div d
    have a := (hy u.1).add (s.mul ((hy j).sub (hy u.1)))
    have y := (hz u.1).add (s.mul ((hz j).sub (hz u.1)))
    have r := a.sub (((Sized.leaf q).mul d).mul ((Sized.leaf v).sub y))
    exact max_le (sized_le xt (unit _)) (sized_le r (Nat.le_of_ble_eq_true rfl))
  exact max_le (sized_le xt (unit _)) (sized_le (Sized.leaf (r:=(t u).2) (e u).2) (unit _))

def rowQ (g : Layout R m) (H : ℚ) (f : Belt R → ℚ × ℚ) (k : Fin m) : T :=
  let u := g.index.symm k
  let i := if u.2=0 then u.1 else g.along u.1
  let a := f u
  let d := f (g.advance u)
  let x := Q.read d.1-Q.read a.1
  let y := Q.read d.2-Q.read a.2
  let c := g.xy i
  let z := g.z i
  let r := (x*(Q.read c.2-Q.read a.2)-y*(Q.read c.1-Q.read a.1)) /
    ((x*x+y*y)*(Q.read H-Q.read z))
  (x,y,r*Scan.negateQ y)

theorem rowQ_eq (g : Layout R m) (H : ℚ) (f : Belt R → ℚ × ℚ) (k : Fin m) :
    let c := g.rowClock H f k
    output (g.rowQ H f k) = (c.1.dx,c.1.dy,c.1.drift) ∧
      expense (g.rowQ H f k) = c.2 := ⟨rfl,rfl⟩

theorem rowQ_size (x : ∀ i, SmallRat2 b (realPair (g.xy i)))
    (z : ∀ i, SmallRat b (g.z i:ℝ)) {H : ℚ} (v : SmallRat b (H:ℝ))
    {f : Belt R → ℚ × ℚ} (s : ∀ i, SmallRat2 b (realPair (f i))) (k : Fin m) :
    Sized3 b (g.rowQ H f k) := by
  let u := g.index.symm k
  let i := if u.2=0 then u.1 else g.along u.1
  have a := Sized.leaf (r:=(f u).1) (s u).1
  have d := Sized.leaf (r:=(f u).2) (s u).2
  have p := (Sized.leaf (r:=(f (g.advance u)).1) (s (g.advance u)).1).sub a
  have q := (Sized.leaf (r:=(f (g.advance u)).2) (s (g.advance u)).2).sub d
  have j := (Sized.leaf (r:=(g.xy i).1) (x i).1).sub a
  have l := (Sized.leaf (r:=(g.xy i).2) (x i).2).sub d
  have t := (p.mul l).sub (q.mul j)
  have r := ((p.mul p).add (q.mul q)).mul ((Sized.leaf v).sub (Sized.leaf (z i)))
  exact ⟨p,q,(t.div r).mul (sized_neg q)⟩

def rowWidth (b : ℕ) := 60*(20*(b+1)+16)

theorem row_bits (x : ∀ i, SmallRat2 b (realPair (g.xy i)))
    (z : ∀ i, SmallRat b (g.z i:ℝ)) {H : ℚ} (v : SmallRat b (H:ℝ))
    (s : ∀ u, SmallRat2 (20*(b+1)) (realPair (g.low n H u))) (k : Fin m) :
    let t := g.rowQ H (g.low n H) k
    max t.1.peak (max t.2.1.peak t.2.2.peak) ≤ 2^rowWidth b ∧
      SmallRat (rowWidth b) ((g.row n H k).drift:ℝ) := by
  intro t
  have p : b ≤ 20*(b+1) := by omega
  have a := rowQ_size (g:=g) (fun i => (x i).mono p) (fun i => (z i).mono p) (v.mono p) s k
  have h : expense t ≤ 60 := Nat.le_of_ble_eq_true rfl
  have l : t.2.2.cost ≤ 60 := by unfold expense at h;omega
  exact ⟨a.peak h,a.2.2.1.mono (Nat.mul_le_mul_right _ l)⟩

end Dyadic.Layout
end VertexDecision
