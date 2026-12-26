import VertexDecision.PolicyBitCost

namespace VertexDecision.PolicyPrint
open Flare Variants ETR

variable {s n m t k b l : ℕ}

theorem slots_le (hs : 1 ≤ s) (hn : n ≤ s) (hm : m ≤ s) :
    slots n m ≤ 19*s^3 ∧ (slots n m).log2 ≤ 3*s.log2 + 8 := by
  have a : slots n m ≤ slots s s := by
    unfold slots reserve labels axes
    gcongr
  have h := a.trans (constants hs).2.2.2
  refine ⟨h,?_⟩
  by_cases e : slots n m = 0
  · simp [e]
  refine ((Nat.log2_lt e).mpr ?_).le
  apply lt_of_le_of_lt h
  rw [show 3*s.log2+8 = 5+(s.log2+1)*3 by omega,pow_add,pow_mul]
  exact Nat.mul_lt_mul_of_lt_of_le (by decide) (Nat.pow_le_pow_left Nat.lt_log2_self.le 3)
    (by positivity)

def outputBound (s : ℕ) := (24514 + 5892*s.log2)*s^4

theorem cost_le (p : Policy) (hs : 1 ≤ s) (hn : n ≤ s) (hm : m ≤ s) (ht : t ≤ s)
    (hb : b ≤ s) (hk : k ≤ s) (hl : l ≤ s) :
    bitCost n m t b k l p ≤ outputBound s := by
  obtain ⟨a,x,y,_⟩ := constants hs
  obtain ⟨sv,lg⟩ := slots_le hs hn hm
  have x' : shortCost n t b k p ≤ 982*s^4 := by
    apply le_trans (short_le p hn ht hb hk)
    exact (Nat.add_le_add x y).trans_eq (by ring)
  have y' : budget n b ≤ 103*s^3 := by
    apply le_trans _ a
    unfold budget
    gcongr
  have lo := Nat.log2_le_self s
  have w : width (slots n m) 0 ≤ 6*s.log2 + 22 := by unfold width; omega
  have w' : width (slots n m) (2*l+4) ≤ 28*s := by unfold width; omega
  have s3 := Nat.pow_le_pow_right hs (show 3 ≤ 4 by decide)
  have s4 : 1 ≤ s^4 := Nat.one_le_pow _ _ hs
  calc
    bitCost n m t b k l p ≤ 19*s^4 + s^4 + (28*s)*(103*s^3) +
        (6*s.log2+22)*(982*s^4) + 6*s^4 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (sv.trans (Nat.mul_le_mul_left 19 s3)) s4)
          (Nat.mul_le_mul w' y')) (Nat.mul_le_mul w x')) (by omega)
    _ = outputBound s := by unfold outputBound; ring

variable (a : Table) (h : 0 < a.rows.length ∧ 0 < a.coordinates.length)

theorem rows_le :
    corners (List.finRange a.rows.length) (a.read h).row ≤ a.size := by
  have g : (List.finRange a.rows.length).map a.rows.get = a.rows := by
    apply List.ext_getElem
    · simp
    intro i _ _
    rw [List.getElem_map,List.getElem_finRange]
    rfl
  have sum (ls : List (Fin a.rows.length)) :
      corners ls (a.read h).row ≤ ((ls.map a.rows.get).map List.length).sum := by
    induction ls with
    | nil => simp [corners]
    | cons i ls ih =>
      simp only [corners,List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (List.length_filterMap_le _ _) ih
  have e := sum (List.finRange a.rows.length)
  rw [g] at e
  have w := Table.readWork_le a
  unfold Table.readWork at w
  omega

theorem arity_le (i : Fin a.rows.length) : ((a.read h).row i).length ≤ a.size := by
  have t := Table.part List.length (List.get_mem a.rows i)
  have w := Table.readWork_le a
  unfold Table.readWork at w
  exact (List.length_filterMap_le _ _).trans (show (a.rows.get i).length ≤ a.size by omega)

theorem coord_le : CoordBound (a.read h).coord a.size := by
  intro i
  have p := Table.part Table.pointCost (List.get_mem a.coordinates i)
  rw [Table.pointCost] at p
  have r (z : ℤ) (hz : RealSystem.Circuit.digits z ≤ a.size) : |z| ≤ 2^a.size :=
    (RealSystem.Circuit.digits_bound z).le.trans (pow_le_pow_right₀ (by norm_num) hz)
  change |(a.coordinates.get i).1| ≤ _ ∧ |(a.coordinates.get i).2.1| ≤ _ ∧
    |(a.coordinates.get i).2.2| ≤ _
  exact ⟨r _ (by unfold Table.size; omega),r _ (by unfold Table.size; omega),
    r _ (by unfold Table.size; omega)⟩

abbrev InputFrame (a : Table) := Frame (Fin a.rows.length) (Fin a.coordinates.length)

def emit (d : InputFrame a) (p : Policy) : Binary.Word :=
  if hp : 0 < a.rows.length ∧ 0 < a.coordinates.length then print (a.read hp) d p
  else Binary.sentence Binary.reject.2

theorem table_upper (d : InputFrame a) (p : Policy)
    {face : Fin a.rows.length → V3 → Prop}
    {adj : Fin a.coordinates.length → Fin a.coordinates.length → Prop}
    (P : PolyhedralSphere face (spatial ∘ (a.read h).coord) (uses (a.read h).row) adj) :
    (emit a d p).length ≤ outputBound (Binary.table a).length ∧
    (Binary.sat (emit a d p) ↔
      Unfolds p d (spatial ∘ (a.read h).coord) (uses (a.read h).row)) := by
  rw [emit,dite_eq_left h]
  have u := (Binary.table_length a).1
  have deg (v : Fin a.coordinates.length) :
      (star (List.finRange a.rows.length) (a.read h).row v).length ≤ a.rows.length :=
    (List.length_filter_le _ _).trans_eq List.length_finRange
  have n : a.rows.length ≤ (Binary.table a).length := by unfold Table.size at u; omega
  have m : a.coordinates.length ≤ (Binary.table a).length := by unfold Table.size at u; omega
  refine ⟨(print_length _ d p deg (arity_le a h) (coord_le a h)).trans
    (cost_le p (h.1.trans_le n) n m ((rows_le a h).trans u) u n u),?_⟩
  rw [print,encode_sat]
  exact correct _ _ d _ _ (by simp) p P

end VertexDecision.PolicyPrint
