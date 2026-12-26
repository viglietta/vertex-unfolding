import VertexDecision.PatchMeter

namespace VertexDecision.Cap.Patch.Select.Meter
open DiskSection.Alg
variable {V T P I : Type} {l : ℕ} (m : Header V T P) (q : Recipe V T P I l) (n : ℕ)

def roofZ := Q.read m.H + Q.read m.h*(Q.read 1+Q.read m.r)

theorem roofZ_ok : (roofZ m).val = m.top ∧ (roofZ m).cost = 7 := ⟨rfl,rfl⟩

def slotZ (b : Bool) (p : P) : Fin 3 → ℚ × ℕ
  | 0 => let y := mouth (m.wall b p) b false m.h m.r; (m.H-y.1.2,y.2+2)
  | 1 => ((roofZ m).val,(roofZ m).cost)
  | 2 => let y := mouth (m.wall b p) b true m.h m.r; (m.H-y.1.2,y.2+2)

theorem slotZ_ok (b : Bool) (p : P) (i : Fin 3) :
    (slotZ m b p i).1 = m.slotZ b p i ∧ (slotZ m b p i).2 ≤ 182 := by
  have u (j : Bool) := mouth_ok (m.wall b p) b j m.h m.r
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
  · exact ⟨congrArg (fun y : Point × ℚ => m.H-y.2) (u false).1,Nat.add_le_add_right (u false).2 2⟩
  · exact ⟨rfl,Nat.le_of_ble_eq_true rfl⟩
  exact ⟨congrArg (fun y : Point × ℚ => m.H-y.2) (u true).1,Nat.add_le_add_right (u true).2 2⟩

def level : Corner V T P → ℚ × ℕ
  | .inl _ => (m.H,1)
  | .inr (_,.inl (.inl _)) => ((roofZ m).val,(roofZ m).cost)
  | .inr (i,.inl (.inr p)) => slotZ m false p i
  | .inr (i,.inr p) => slotZ m true p i

theorem level_ok (i : Corner V T P) :
    (level m i).1 = m.level i ∧ (level m i).2 ≤ 182 := by
  rcases i with v|⟨i,(t|p)|p⟩
  · exact ⟨rfl,Nat.le_of_ble_eq_true rfl⟩
  · exact ⟨rfl,Nat.le_of_ble_eq_true rfl⟩
  · exact slotZ_ok m false p i
  exact slotZ_ok m true p i

def loc (i : Corner V T P) : Space × ℕ :=
  let a := projected m q n i
  let z := level m i
  ((a.1.1,m.δ*a.1.2,z.1),a.2+z.2+3)

theorem loc_ok (i : Corner V T P) :
    (loc m q n i).1 = m.location q n i ∧ (loc m q n i).2 ≤ 410+180+20 := by
  obtain ⟨p,h⟩ := projected_ok m q n i
  obtain ⟨v,f⟩ := level_ok m i
  simp only [loc,p,v]
  exact ⟨rfl,by omega⟩

def flip (a b c : ℚ) :=
  let x := Q.read a-Q.read c
  let y := Q.read b-Q.read c
  (decide (|x.val| < |y.val|), x.cost+y.cost+3)

theorem flip_ok (a b c : ℚ) :
    (flip a b c).1 = Pins.Parameters.flipLong a b c ∧ (flip a b c).2 = 9 := ⟨rfl,rfl⟩

def choice (i : I) :=
  let t := q.tri i
  let x (a) := (loc m q n a).1.1
  flip (x (.inr t.a)) (x (.inr t.b)) (x t.c)

theorem choice_ok (i : I) : (choice m q n i).1 = m.switches q n i ∧ (choice m q n i).2 = 9 := by
  simp only [choice,(loc_ok _ _ _ _).1]
  exact flip_ok _ _ _

def liftZ {r : ℕ} (i : Fin r) :=
  roofZ m + Q.read m.r*(Q.read i.val+Q.read 1)/(Q.read r+Q.read 1)

theorem liftZ_ok {r : ℕ} (i : Fin r) :
    (liftZ m i).val = m.top + m.r*(i.val+1:ℚ)/(r+1) ∧ (liftZ m i).cost ≤ 20 :=
  ⟨rfl,Nat.le_of_ble_eq_true rfl⟩

end VertexDecision.Cap.Patch.Select.Meter
