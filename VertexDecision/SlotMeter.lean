import VertexDecision.MarkerClock

namespace VertexDecision.Cap.Patch.Select.Meter
open DiskSection.Alg

def wall (p q a : Point) (H z α : ℚ) :=
  let v := sub q p
  let u := sub a p
  let t := (v.1*u.2-v.2*u.1)/(prod v v*(Q.read H-Q.read z))
  let x := t*(Q.read 0-v.2)
  let y := t*v.1
  (Wall.mk p (out v) (x.val,y.val) α,fee v+x.cost+y.cost+3)

theorem wall_ok (p q a : Point) (H z α : ℚ) :
    (wall p q a H z α).1 = wallAt p q a H z α ∧ (wall p q a H z α).2 ≤ 100 := by
  constructor
  · unfold wallAt
    dsimp only
    rw [← zero_sub]
    rfl
  exact Nat.le_of_ble_eq_true rfl

def mouth (u : Wall) (b i : Bool) (h r : ℚ) :=
  let y := Q.read u.rate*Q.read h
  let t := if b then Q.read 1-(if i then y else y+y*y) else (if i then y+y*y else y)
  let v := Q.read (-h)*(Q.read 1+Q.read r*t*(Q.read 1-t))
  let x := Q.read u.a.1+t*Q.read u.span.1+v*Q.read u.speed.1
  let z := Q.read u.a.2+t*Q.read u.span.2+v*Q.read u.speed.2
  (((x.val,z.val),v.val),x.cost+z.cost+v.cost+3)

theorem mouth_ok (u : Wall) (b i : Bool) (h r : ℚ) :
    (mouth u b i h r).1 = u.fit b i h r ∧ (mouth u b i h r).2 ≤ 180 := by
  cases b <;> cases i <;> simp only [Wall.fit,sq] <;> exact ⟨rfl,Nat.le_of_ble_eq_true rfl⟩

variable {V T P I : Type} {l : ℕ} (m : Header V T P) (q : Recipe V T P I l) (n : ℕ)

def mini (s : Side T) :=
  let x := q.centers n s.2
  let v := sub x (m.origin (q.base (s.1+2,s.2)))
  let a := Q.read x.1+Q.read m.ν*v.1
  let b := Q.read x.2+Q.read m.ν*v.2
  ((a.val,b.val),a.cost+b.cost+2)

theorem mini_ok (s : Side T) :
    (mini m q n s).1 = m.mini q n s ∧ (mini m q n s).2 ≤ 20 :=
  ⟨rfl,Nat.le_of_ble_eq_true rfl⟩

def notch (b : Bool) (p : P) :=
  let x := mouth (m.wall b p) b false m.h m.r
  let z := mouth (m.wall b p) b true m.h m.r
  let y := mini m q n (m.key b p)
  let t (k : Point → ℚ) :=
    (Q.read 1-Q.read m.ν)*(Q.read ((2:ℚ)⁻¹)*(Q.read (k x.1.1)+Q.read (k z.1.1)))+
    Q.read m.ν*Q.read (k y.1)
  let u := t Prod.fst
  let v := t Prod.snd
  ((u.val,v.val),x.2+z.2+y.2+u.cost+v.cost)

theorem notch_ok (b : Bool) (p : P) :
    (notch m q n b p).1 = m.notch q n b p ∧ (notch m q n b p).2 ≤ 410 := by
  have x := mouth_ok (m.wall b p) b false m.h m.r
  have y := mini_ok m q n (m.key b p)
  have z := mouth_ok (m.wall b p) b true m.h m.r
  constructor
  · simp only [notch,x.1,y.1,z.1]
    rfl
  change (mouth (m.wall b p) b false m.h m.r).2+(mouth (m.wall b p) b true m.h m.r).2+
    (mini m q n (m.key b p)).2+13+13 ≤ 410
  omega

def projected : Corner V T P → Point × ℕ
  | .inl i => (m.origin i,1)
  | .inr (i,.inl (.inl t)) => mini m q n (i,t)
  | .inr (i,.inl (.inr p)) => seat false p i
  | .inr (i,.inr p) => seat true p i
where
  seat (b : Bool) (p : P) : Fin 3 → Point × ℕ
    | 0 => let x := mouth (m.wall b p) b false m.h m.r; (x.1.1,x.2)
    | 1 => notch m q n b p
    | 2 => let x := mouth (m.wall b p) b true m.h m.r; (x.1.1,x.2)

theorem seat_ok (b : Bool) (p : P) (i : Fin 3) :
    (projected.seat m q n b p i).1 = m.slotXY q n b p i ∧
    (projected.seat m q n b p i).2 ≤ 410 := by
  have t (a : Bool) := mouth_ok (m.wall b p) b a m.h m.r
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
  · exact ⟨congrArg Prod.fst (t false).1,(t false).2.trans (by decide)⟩
  · exact notch_ok m q n b p
  exact ⟨congrArg Prod.fst (t true).1,(t true).2.trans (by decide)⟩

theorem projected_ok (i) :
    (projected m q n i).1 = m.uv q n i ∧ (projected m q n i).2 ≤ 410 := by
  rcases i with v|⟨i,(t|p)|p⟩
  · exact ⟨rfl,show 1 ≤ 410 by decide⟩
  · have z := mini_ok m q n (i,t)
    exact ⟨z.1,z.2.trans (by decide)⟩
  · exact seat_ok m q n false p i
  exact seat_ok m q n true p i

end VertexDecision.Cap.Patch.Select.Meter
