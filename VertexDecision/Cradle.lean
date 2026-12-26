import VertexDecision.SocketFit

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

abbrev Seat := Fin 17

def xc (i : Seat) : ℤ :=
  if i.val = 0 then -4 else if i.val = 16 then 4 else max (-6) (min 6 (2*(i.val:ℤ)-16))
def yc (i : Seat) : ℤ := 2*(min 4 (min (i.val-1) (15-i.val)) : ℕ)

def slot (i : Seat) (marked : Bool) : Label :=
  if marked then (if i.val%2 = 0 then .single else .double) else .plain

def westC (i : Seat) := slot i (i.val == 0 || (6 ≤ i.val && i.val ≤ 11) || i.val ≥ 15)
def eastC (i : Seat) := slot i (i.val ≤ 1 || (5 ≤ i.val && i.val ≤ 10) || i.val == 16)
def outerC (i : Seat) := slot i ((1 ≤ i.val && i.val ≤ 4) || i.val == 8 || (12 ≤ i.val && i.val ≤ 15))
def innerC (i : Seat) := slot i ((2 ≤ i.val && i.val ≤ 5) || (11 ≤ i.val && i.val ≤ 14))
def southC (u : Bool) (i : Seat) := if u then innerC i else outerC i
def northC (u : Bool) (i : Seat) := if u then outerC i else innerC i

def seat (d : V2) (u : Bool) (i : Seat) : V2 :=
  (d.1+xc i,d.2 + if u then (yc i:ℝ) else -(yc i:ℝ))

def cradle (s : ℝ) (d : V2) (u : Bool) (i : Seat) :=
  tile s (seat d u i) E N (southC u i) (eastC i) (northC u i) (westC i)

theorem cradle_allowed (u : Bool) (i : Seat) :
    Allowed (southC u i) (eastC i) (northC u i) (westC i) := by
  cases u <;> fin_cases i <;> unfold Allowed <;> decide

def matched (a b : Label) := a.bond = true ∧ b.bond = true ∧ a.owns ≠ b.owns

theorem cradle_joints (i : Fin 16) :
    let a := i.castSucc
    let b := i.succ
    (xc b = xc a + 2 ∧ yc b = yc a ∧ matched (eastC a) (westC b)) ∨
    (xc a = xc b + 2 ∧ yc b = yc a ∧ matched (westC a) (eastC b)) ∨
    (xc b = xc a ∧ yc b = yc a + 2 ∧ matched (outerC a) (innerC b)) ∨
    (xc b = xc a ∧ yc a = yc b + 2 ∧ matched (innerC a) (outerC b)) := by
  fin_cases i <;> unfold matched <;> decide

theorem cradle_ends : (eastC 0).owns = false ∧ (eastC 0).bond = true ∧
    (westC 16).owns = false ∧ (westC 16).bond = true ∧
    (outerC 8).owns = false ∧ (outerC 8).bond = true := by decide

variable {s : ℝ} {d p z : V2} {u w : Bool} {i j : Seat} {A : Set V2}

theorem rail_seats (s : ℝ) (i : Fin 5) : rail s i = cradle s 0 false ⟨i.val+6,by omega⟩ := by
  have e : beamCenter i = seat 0 false ⟨i.val+6,by omega⟩ := by
    fin_cases i <;> norm_num [beamCenter,seat,xc,yc]
  rw [rail,cradle,e]
  fin_cases i <;> rfl

theorem cradle_spread (h : i ≠ j) :
    xc i+2 ≤ xc j ∨ xc j+2 ≤ xc i ∨ yc i+2 ≤ yc j ∨ yc j+2 ≤ yc i := by
  have diff : i.val ≠ j.val := fun k => h (Fin.ext k)
  unfold xc yc
  omega

theorem cradle_range (i : Seat) : -6 ≤ (xc i:ℝ) ∧ (xc i:ℝ) ≤ 6 ∧ 0 ≤ (yc i:ℝ) ∧
    (yc i:ℝ) ≤ 8 ∧ ((xc i:ℝ) ≤ -4 ∨ 4 ≤ (xc i:ℝ) ∨ (yc i:ℝ) = 8) := by
  have h : -6 ≤ xc i ∧ xc i ≤ 6 ∧ 0 ≤ yc i ∧ yc i ≤ 8 ∧
      (xc i ≤ -4 ∨ 4 ≤ xc i ∨ yc i = 8) := by
    unfold xc yc
    omega
  exact_mod_cast h

theorem cradle_box (pos : 0 < s) (sm : s ≤ 1/10000) (d : V2) (u : Bool) (i : Seat) :
    Within (seat d u i) (cradle s d u i) := fun _ hz => (tile_square pos sm hz).near

theorem cradle_disjoint (pos : 0 < s) (sm : s ≤ 1/10000) (d : V2) (u : Bool) :
    Pairwise (fun i j => Apart (cradle s d u i) (cradle s d u j)) := by
  intro i j h
  apply (cradle_box pos sm d u i).gap (cradle_box pos sm d u j)
  have m : (xc i:ℝ)+2 ≤ xc j ∨ (xc j:ℝ)+2 ≤ xc i ∨
      (yc i:ℝ)+2 ≤ yc j ∨ (yc j:ℝ)+2 ≤ yc i := by exact_mod_cast cradle_spread h
  simp only [seat]
  rcases m with a|a|a|a
  · exact .inl (by linarith)
  · exact .inr (.inl (by linarith))
  · right; right
    cases u
    · exact .inr (by simp; linarith)
    · exact .inl (by simp; linarith)
  · right; right
    cases u
    · exact .inl (by simp; linarith)
    · exact .inr (by simp; linarith)

theorem cradle_height (pos : 0 < s) (sm : s ≤ 1/10000) (d : V2) (i : Seat) :
    low (cradle s d false i) (d.2+1) ∧ high (cradle s d true i) (d.2-1) := by
  have v := (cradle_range i).2.2.1
  constructor
  · intro z hz
    have h := (abs_le.mp (cradle_box pos sm d false i z hz).2).2
    simp only [Prod.snd_sub,seat,Bool.false_eq_true,ite_false] at h
    linarith
  · intro z hz
    have h := (abs_le.mp (cradle_box pos sm d true i z hz).2).1
    simp only [Prod.snd_sub,seat,ite_true] at h
    linarith

def RoomFor (d : V2) (u : Bool) (A : Set V2) :=
  (∀ z ∈ A, |z.1-d.1| ≤ 3) ∧
    (if u then low A (d.2+7) else high A (d.2-7))

theorem RoomFor.apart (room : RoomFor d u A) (pos : 0 < s) (sm : s ≤ 1/10000) (i : Seat) :
    Apart A (cradle s d u i) := by
  obtain ⟨a,b⟩ := room
  have bx := cradle_box pos sm d u i
  simp only [Within,Slide.Near,abs_le,Prod.fst_sub,Prod.snd_sub,seat] at bx
  rcases (cradle_range i).2.2.2.2 with l|r|h
  · apply backward
    apply WestOf.side (h := d.1-3)
    · intro z hz; linarith [bx z hz]
    · intro z hz; linarith [(abs_le.mp (a z hz)).1]
  · apply WestOf.side (h := d.1+3)
    · intro z hz; linarith [(abs_le.mp (a z hz)).2]
    · intro z hz; linarith [bx z hz]
  · cases u
    · simp only [Bool.false_eq_true,ite_false] at bx b
      apply backward
      apply low.over _ b
      intro z hz; linarith [bx z hz]
    · simp only [ite_true] at bx b
      apply b.over
      intro z hz; linarith [bx z hz]

theorem jaw_room (pos : 0 < s) (sm : s ≤ 1/10000) (d : V2) (u w : Bool) :
    RoomFor d u (jaw s d u w) := by
  constructor
  · intro z hz
    obtain ⟨m,n,_⟩ := jaw_limits pos sm hz
    have k := m.1
    cases w <;> simp only [hand,ite_true,Bool.false_eq_true,ite_false,abs_le] at k n ⊢ <;>
      constructor <;> linarith
  · obtain ⟨l,h⟩ := jaw_height pos sm d u w
    cases u
    · exact h.ext (by linarith)
    · exact l.ext (by linarith)

end VertexDecision.Lock.Plate
