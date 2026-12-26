import Bloom.LogicBase

namespace Bloom.Logic
variable {m : Nat} {A : Type}

def bit (a : Bool) : Int := if a then 1 else 0
def imb (r : Reg m) :=
  ((List.finRange m).map (fun i => bit (r (i,true)) + bit (r (i,false)) - 1)).sum

def N (t : Test m A) := 4*m + 1 + t.as.length
def sq (t : Test m A) : Int := ((N t : Int)+1)*((N t : Int)+1)
def H (t : Test m A) := 10000 * sq t
def fifth (t : Test m A) := 20000000 * ((K t : Int) * sq t)
def M (t : Test m A) := 5*fifth t

def terms (t : Test m A) (b : State m A) :=
  ((pairs m).map (fun i => M t * bit (b.Y i))) ++
  [-M t * bit b.z] ++
  (t.as.map fun i => (t.weight (.inr (.inr i)) : Int) * bit (b.aux i)) ++
  ((pairs m).map (fun i => M t * bit (b.X i)))

def series (xs : List Int) : Int :=
  (xs.zipIdx.map fun p => ((p.2 : Int)+1)*p.1).sum

def W (t : Test m A) (b : State m A) := series (terms t b)
def J (t : Test m A) (b : State m A) :=
  (H t * M t) * (2*(imb b.X - imb b.Y)+1) + 20*W t b

def low (t : Test m A) (b : State m A) :=
  8*(fifth t * (4*imb b.X + 5*imb b.Y - 5*bit b.z) +
      (ell t b : Int) - K t * bit b.z) + 2*bit (b.X (t.first,true))
def high (t : Test m A) (b : State m A) :=
  8*(fifth t * (6*imb b.X + 5*imb b.Y - 6*bit b.z) +
      (ell t b : Int) - K t * bit b.z) - 2*bit (b.Y (t.second,true))

def Lm (t : Test m A) := 8*((t.T : Int)-M t-K t)-1
def Le (t : Test m A) := 8*(t.T : Int)+1
def Um (t : Test m A) := 8*(t.T : Int)+1
def Ue (t : Test m A) := 8*((t.T : Int)-6*fifth t-K t)-1

def Ordinary (t : Test m A) (b : State m A) :=
  Lm t ≤ low t b ∧ 0 ≤ J t b ∧ high t b ≤ Um t
def Entry (t : Test m A) (b : State m A) :=
  Le t ≤ low t b ∧ 0 ≤ J t b ∧ high t b ≤ Um t
def Exit (t : Test m A) (b : State m A) :=
  Lm t ≤ low t b ∧ 0 ≤ J t b ∧ high t b ≤ Ue t

def Edit (t : Test m A) (a b : State m A) := Ordinary t a ∧ Ordinary t b ∧ Change a b

def toll (a b : State m A) := if a.z = b.z then 0 else 1

theorem sum_le {I : Type} (xs : List I) (w : I → Nat) (b : I → Bool) :
    sumBits xs w b ≤ sumBits xs w (fun _ => true) := by
  unfold sumBits
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons,ite_true] at *
    split <;> omega

theorem ell_le (t : Test m A) (b : State m A) : ell t b ≤ K t :=
  Nat.add_le_add (Nat.add_le_add (sum_le _ _ b.X) (sum_le _ _ b.Y)) (sum_le _ _ b.aux)

theorem fifth_scale (t : Test m A) : 20000000 * (K t : Int) ≤ fifth t := by
  have p : (1 : Int) ≤ sq t := Int.mul_pos (by omega) (by omega)
  have q : (K t : Int) * 1 ≤ K t * sq t := Int.mul_le_mul_of_nonneg_left p (by omega)
  rw [Int.mul_one] at q
  unfold fifth
  omega

theorem entry_ordinary {t : Test m A} {b : State m A} (h : Entry t b) : Ordinary t b := by
  refine ⟨?_,h.2⟩
  have := fifth_scale t
  have l := h.1
  unfold Lm M
  unfold Le at l
  omega

theorem exit_ordinary {t : Test m A} {b : State m A} (h : Exit t b) : Ordinary t b := by
  refine ⟨h.1,h.2.1,?_⟩
  have := fifth_scale t
  have u := h.2.2
  unfold Um
  unfold Ue at u
  omega

end Bloom.Logic
