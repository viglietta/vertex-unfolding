import Bridge.SimStep

namespace Bridge.Sim
open Complexity SAT FiniteRows

theorem reads_congr {M : Machine} {W : Nat} {x y : Assignment}
    (h : ∀ i, i < size M W → x i = y i) (r : FiniteRows.Row M W) :
    Reads r x ↔ Reads r y := by
  unfold Reads
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [h _ (CSPSAT.atomIndex_lt (i,j))]

theorem eventual_ext (M : Machine) (W : Nat) (x y : Assignment)
    (h : ∀ i, i < size M W → x i = y i) : eventual M W x ↔ eventual M W y := by
  unfold eventual
  rw [h _ (one_lt_size M W)]
  simp only [reads_congr h]

theorem bit_eventual (M : Machine) (W : Nat) (x : Assignment) (hx : x 1 = true) :
    eventual M W x := .inl hx

theorem read_bit {M : Machine} {W : Nat} {x : Assignment} {r : Row M W} (h : Reads r x) :
    x 1 = true ↔ r (stateSlot W) = decisionValue M true := by
  have idx : CSPSAT.atomIndex (stateSlot W,decisionValue M true) = 1 := by
    simp [CSPSAT.atomIndex,stateSlot,decisionValue]
  rw [← idx]
  exact h _ _

theorem eventual_reads {M : Machine} {W : Nat} (hw : 0 < W) {x : Assignment} {r : Row M W}
    (hr : Reads r x) :
    eventual M W x ↔ ∃ t, Tableau.iterate (CookLevin.transitionSystem M W hw) t r
      (stateSlot W) = decisionValue M true := by
  constructor
  · rintro (h | ⟨_,s,hs,w⟩)
    · exact ⟨0,(read_bit hr).mp h⟩
    · rw [hr.only hs]
      exact w
  · exact fun p => .inr ⟨hw,r,hr,p⟩

theorem absorbing {M : Machine} {W : Nat} (hw : 0 < W) (r : Row M W)
    (h : r (stateSlot W) = decisionValue M true) :
    Tableau.next (CookLevin.transitionSystem M W hw) r (stateSlot W) = decisionValue M true := by
  have hc : coordinate W (stateSlot W) = Cell.state := coordinate_slot .state
  have accept : decodeControl M (decisionValue M true) = Control.halted true :=
    decodeControl_controlValue M (.halted true)
  simp only [Tableau.next,CookLevin.transitionSystem,transitionTree,hc,
    transitionTreeCell,LocalConstraint.Tree.eval,h,accept,haltTree]

theorem shifted {m d : Nat} (sys : Tableau.System m d) (t : Nat) (r : Tableau.Row m d) :
    Tableau.iterate sys t (Tableau.next sys r) = Tableau.iterate sys (t+1) r := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (Tableau.next sys) ih

theorem step_iff (M : Machine) (c k : Nat) (w : Complexity.Word) (x : Assignment)
    (h : evalCNF x (formula M c k w) = true) :
    eventual M (width c k w) x ↔
      eventual M (width c k w) (fun i => x (size M (width c k w)+i)) := by
  obtain ⟨r,hx,hy⟩ := (step_reads M c k w x).mp h
  have hw : 0 < width c k w := Nat.succ_pos _
  rw [eventual_reads hw hx,eventual_reads hw hy]
  simp only [shifted]
  constructor
  · rintro ⟨t,ht⟩
    cases t with
    | zero => exact ⟨0,absorbing hw r ht⟩
    | succ t => exact ⟨t,ht⟩
  · rintro ⟨t,ht⟩
    exact ⟨t+1,ht⟩

theorem width_fits (M : Machine) (c k : Nat)
    (fit : TapeSpace.Fits M (powerBound c k)) :
    TapeSpace.Fits M (fun n => powerBound c k n + 1) :=
  fun w t => Nat.le_succ_of_le (fit w t)

theorem init_iff (M : Machine) (c k : Nat) (w : Complexity.Word) (x : Assignment)
    (fit : TapeSpace.Fits M (powerBound c k))
    (h : evalCNF x (initFormula M c k w) = true) :
    eventual M (width c k w) x ↔ Accepts M w := by
  have hinit := (init_reads M c k w x).mp h
  have hw : 0 < width c k w := Nat.succ_pos _
  rw [eventual_reads hw hinit, TapeSpace.accepts_iff_window (width_fits M c k fit) w]
  apply exists_congr
  intro t
  rw [CookLevin.iterate_initialRow, encode_accepted_iff]
  rfl

theorem row_reads (M : Machine) (W : Nat) (w : Complexity.Word) (t : Nat) (hw : 0 < W) :
    Reads (Tableau.iterate (CookLevin.transitionSystem M W hw) t (CookLevin.initialRow M W w))
      (rowAt M W w t) := by
  rw [CookLevin.iterate_initialRow]
  exact reads_self _

theorem step_sat (M : Machine) (c k : Nat) (w : Complexity.Word) (t : Nat) (x : Assignment)
    (hx : ∀ i, i < size M (width c k w) → x i = rowAt M (width c k w) w t i)
    (hy : ∀ i, i < size M (width c k w) →
      x (size M (width c k w)+i) = rowAt M (width c k w) w (t+1) i) :
    evalCNF x (formula M c k w) = true := by
  have hw : 0 < width c k w := Nat.succ_pos _
  apply (step_reads M c k w x).mpr
  refine ⟨_,(reads_congr hx _).mpr (row_reads M _ w t hw),?_⟩
  exact (reads_congr (x:=fun i => x (size M (width c k w)+i)) hy _).mpr (row_reads M _ w (t+1) hw)

theorem row_accepts (M : Machine) (c k : Nat) (w : Complexity.Word)
    (fit : TapeSpace.Fits M (powerBound c k)) (h : Accepts M w) :
    ∃ t, rowAt M (width c k w) w t 1 = true := by
  obtain ⟨t,ht⟩ := (TapeSpace.accepts_iff_window (width_fits M c k fit) w).mp h
  refine ⟨t,?_⟩
  apply (read_bit (r := FiniteRows.encode M (width c k w) (boundedRun M (width c k w) t w))
    (reads_self _)).mpr
  exact (encode_accepted_iff _ _ _).mpr ht

end Bridge.Sim
