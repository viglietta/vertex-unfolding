import Blooming.SearchBinary
import Bridge.PassSearch

namespace Bloom.Search.Binary
open Bridge Complexity ConvexUnfolding SectionE.RegisteredPairMaps
variable {n : Nat}

def pack : List Word → Word
  | [] => []
  | u::us => true :: pairWords u (pack us)

theorem pack_inj : Function.Injective pack := by
  intro a b h
  induction a generalizing b with
  | nil => cases b <;> simp_all [pack]
  | cons u us ih =>
    cases b with
    | nil => simp [pack] at h
    | cons v vs =>
      simp only [pack,List.cons.injEq,true_and] at h
      have e := congrArg firstWord h
      have q := congrArg secondWord h
      rw [firstWord_pair,firstWord_pair] at e
      rw [secondWord_pair,secondWord_pair] at q
      rw [e,ih q]

def Disjunction (w : Word) := ∃ qs, pack qs = w ∧ ∃ q ∈ qs, Language q

theorem packed_iff {solve : Word → Bool} (spec : ∀ w, solve w = true ↔ Disjunction w)
    (qs : List Word) : solve (pack qs) = true ↔ ∃ q ∈ qs, Language q := by
  rw [spec]
  exact ⟨fun ⟨_,e,h⟩ => pack_inj e ▸ h,fun h => ⟨qs,rfl,h⟩⟩

theorem pack_length (qs : List Word) (k : Nat) (h : ∀ q ∈ qs, q.length ≤ k) :
    (pack qs).length ≤ qs.length * (2*k+2) := by
  induction qs with
  | nil => simp [pack]
  | cons q qs ih =>
    have a := h q List.mem_cons_self
    have b := ih fun x e => h x (List.mem_cons_of_mem _ e)
    rw [pack,List.length_cons,pairWords_length,List.length_cons,Nat.succ_mul qs.length]
    omega

def limit (l : Nat) := (l+1)*(l+1)*(2*queryLimit l+2)
theorem limit_poly : PolynomialBound limit :=
  let u := PolynomialBound.identity.add (PolynomialBound.constant 1)
  (u.mul u).mul (((PolynomialBound.constant 2).mul query_poly).add (PolynomialBound.constant 2))

def batch (m : Mode) (a : Raw n) (s : Pose n) (i : Fin n) :=
  pack ((formulas a m s i).map (question a.data))

theorem batch_size (d : Target.Drawing n) (m : Mode) (s : Pose n) (i : Fin n) :
    (batch m (extract d.packet) s i).length ≤ limit d.word.length := by
  rw [batch,formulas_extract,data_extract]
  apply Nat.le_trans (pack_length _ (queryLimit d.word.length) ?_)
  · rw [List.length_map,pair_count]
    have a := Nat.add_le_add_right (Nat.le_trans (drawing_header d).1 (drawing_header d).2) 1
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul a a)
  intro q h
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  exact drawing_size d m s i b hb

def candidate (s z : Pose n) :=
  (List.finRange n).find? (fun i => decide (z = toggle s i))

theorem candidate_eq (s z : Pose n) (i : Fin n) :
    candidate s z = some i ↔ z = toggle s i := by
  constructor
  · intro h
    unfold candidate at h
    simpa using List.find?_some h
  intro h
  cases e : candidate s z with
  | none =>
    unfold candidate at e
    have q := List.find?_eq_none.mp e i (List.mem_finRange i)
    simp [h] at q
  | some j =>
    unfold candidate at e
    have q : z = toggle s j := by simpa using List.find?_some e
    by_cases same : i = j
    · rw [same]
    have ne := congrFun (h.symm.trans q) i
    simp [toggle,same] at ne

def gate (solve : Word → Bool) (m : Mode) (l : Nat) (a : Raw n) (s z : Pose n) : Bool :=
  match candidate s z with
  | none => false
  | some i => !solve ((batch m a s i).take (limit l))

theorem gate_ok {solve : Word → Bool} (spec : ∀ w, solve w = true ↔ Disjunction w)
    (m : Mode) (d : Target.Drawing n) (s z : Pose n) :
    gate solve m d.word.length (extract d.packet) s z = true ↔
      Motion.Arc (legal d.solid m) s z := by
  rw [gate]
  cases e : candidate s z with
  | none =>
    refine ⟨by simp,fun ⟨i,h,_⟩ => ?_⟩
    exact False.elim (by rw [(candidate_eq ..).mpr h] at e; contradiction)
  | some i =>
    have eq := (candidate_eq ..).mp e
    have one : Motion.Arc (legal d.solid m) s z ↔ legal d.solid m s i := by
      refine ⟨fun ⟨j,h,g⟩ => ?_,fun g => ⟨i,eq,g⟩⟩
      have ne := Option.some.inj (((candidate_eq ..).mpr h).symm.trans e)
      exact ne ▸ g
    dsimp only
    rw [one,List.take_of_length_le (batch_size d m s i),Bool.not_eq_true',
      ←Bool.not_eq_true,batch,packed_iff spec]
    have h : (∃ q ∈ (formulas (extract d.packet) m s i).map
        (question (extract d.packet).data), Language q) ↔ ¬ legal d.solid m s i := by
      rw [formulas_extract,data_extract,illegal_iff_exists_reals d.correct]
      simp [Sat,language_iff]
    rw [h,not_not]

end Bloom.Search.Binary
