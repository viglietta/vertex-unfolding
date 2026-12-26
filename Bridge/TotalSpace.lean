import Bridge.Binary
import Bridge.Search

namespace Bridge.TotalSpace

open Complexity SingleCut Wire

def fields (w : Word) : Word × Word × Word := (Binary.unpack w).getD ([],[],[])

def base (w : Word) : Word := (fields w).1

def Framed (w : Word) : Prop :=
  (Binary.unpack w).isSome = true ∧
  (fields w).2.1.length = Width (base w) ∧ (fields w).2.2.length = Width (base w)

instance (w : Word) : Decidable (Framed w) := by
  unfold Framed
  infer_instance

def start (r : Rule) (w : Word) : Space.State (Masks.Mask (Width (base w))) :=
  if Framed w then
    Decision.start (test r (base w)) (Binary.cuts _ (fields w).2.1) (Binary.cuts _ (fields w).2.2)
  else (.done false, [])

theorem base_length (w : Word) : (base w).length ≤ w.length := by
  unfold base fields
  cases e : Binary.unpack w with
  | none => simp
  | some q =>
    obtain ⟨bits,a,z⟩ := q
    simp only [Option.getD_some]
    rw [Binary.exact_input e, Binary.encode, pairWords_length]
    omega

theorem run_eq (r : Rule) (w : Word) :
    Binary.run r w =
      if Framed w then Decision.decidePath (test r (base w))
        (Binary.cuts _ (fields w).2.1) (Binary.cuts _ (fields w).2.2)
      else false := by
  cases e : Binary.unpack w with
  | none => simp [Binary.run,Framed,e]
  | some q =>
    obtain ⟨bits,a,z⟩ := q
    have hf : fields w = (bits,a,z) := by simp [fields,e]
    unfold base
    rw [hf]
    simp [Binary.run,Framed,base,hf,e]

theorem returns (r : Rule) (w : Word) :
    Reach (Decision.transition (test r (base w))) (start r w) (.done (Binary.run r w), []) := by
  rw [run_eq]
  unfold start
  split
  · exact Decision.returns _ _ _
  · exact .refl _

theorem start_good (r : Rule) (w : Word) : Space.Good (Width (base w)) (start r w) := by
  unfold start
  split
  · exact Decision.start_good _ _ _
  · exact ⟨_,Space.Fits.empty⟩

theorem query_length (bits : Word) (x : Masks.Mask (Width bits)) :
    (pairWords bits (hinges x)).length = 5*bits.length+1 := by
  rw [pairWords_length,hingeCount,Width]
  omega

def budget (c k n : Nat) := n + Search.budget c k n

theorem budget_poly (c k : Nat) : PolynomialBound (budget c k) :=
  PolynomialBound.identity.add (Search.budget_poly c k)

def Accounted (r : Rule) (D : Machine) (p : Nat → Nat) (w : Word) : Prop :=
  let bits := base w
  let m := Width bits
  let valid := test r bits
  Reach (Decision.transition valid) (start r w) (.done (Binary.run r w), []) ∧
  (∀ x : Masks.Mask m, Accepts D (pairWords bits (hinges x)) ↔ valid x = true) ∧
  ∀ s, Reach (Decision.transition valid) (start r w) s →
    Space.readCode (Masks.decode m) (Space.code (Masks.pack m) s) = s ∧
    (∀ v ∈ Space.code (Masks.pack m) s, v < 2^(m+2)) ∧
    ∀ (x : Masks.Mask m) (t : Nat), w.length + (Space.code (Masks.pack m) s).length * (m+2) +
      (evolve D t (.running (initial D (pairWords bits (hinges x))))).tape.size ≤ p w.length

theorem storage (r : Rule) :
    ∃ (D : Machine) (p : Nat → Nat), PolynomialTimeMachine D ∧ PolynomialBound p ∧
      ∀ w : Word, Accounted r D p w := by
  obtain ⟨D,time,spec⟩ := Verifier.registered r
  obtain ⟨c,k,limit⟩ := TapeSpace.power_width (TapeSpace.of_time time)
  refine ⟨D,budget c k,time,budget_poly c k,?_⟩
  intro w
  refine ⟨returns r w, fun x => spec (base w) (hinges x), ?_⟩
  intro s reached
  let m := Width (base w)
  obtain ⟨len,each⟩ := Space.code_bounds (Masks.pack_bound m)
    (Space.good_of_reach reached (start_good r w))
  refine ⟨Space.read_code (Masks.decode_pack m) s,each,?_⟩
  intro x t
  have small := base_length w
  have width : m ≤ 3*w.length := Nat.mul_le_mul_left 3 small
  have control : (Space.code (Masks.pack m) s).length * (m+2) ≤ Search.searchSize (3*w.length) :=
    Nat.mul_le_mul (Nat.le_trans len (Nat.mul_le_mul_left _ (Nat.add_le_add_right width 1)))
      (Nat.add_le_add_right width 2)
  have tape := limit (pairWords (base w) (hinges x)) t
  rw [query_length] at tape
  have cells := Nat.le_trans tape
    (powerBound_mono c k (show 5*(base w).length+1 ≤ 5*w.length+1 by omega))
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add control cells) _

end Bridge.TotalSpace
