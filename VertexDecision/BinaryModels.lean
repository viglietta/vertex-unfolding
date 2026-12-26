import VertexDecision.BinaryFormula
import VertexDecision.TableGrowth

namespace VertexDecision.Binary
open ETR RealSystem

def sat (x : Word) := ∃ t : Input, sentence t.2 = x ∧ ∃ w, t.2.eval w
def valid (x : Word) := ∃ a : Table, table a = x ∧ a.valid
def restricted (x : Word) := ∃ a : Table, table a = x ∧ a.restricted
def unfolds (x : Word) := ∃ a : Table, table a = x ∧ a.unfolds

def reject : Input := ⟨0,.const false⟩

def trial (x : Word) := ((readInput x).getD (reject,[])).1

def parse (x : Word) : Input :=
  if sentence (trial x).2 = x then trial x else reject

theorem parse_cases (x : Word) : parse x = reject ∨ sentence (parse x).2 = x := by
  by_cases h : sentence (trial x).2 = x
  · exact .inr (by rw [parse,ite_eq_left h]; exact h)
  · exact .inl (ite_eq_right h)

theorem input_ok (t : Input) : parse (sentence t.2) = t := by
  have h := sentence_ok t.2 []
  rw [List.append_nil] at h
  have k : trial (sentence t.2) = t := by
    unfold trial
    rw [h]
    rfl
  rw [parse,k,ite_eq_left rfl]

theorem sat_iff (x : Word) : sat x ↔ ∃ w, (parse x).2.eval w := by
  constructor
  · rintro ⟨t,rfl,e⟩
    rwa [input_ok]
  · rcases parse_cases x with k|k
    · rw [k]
      rintro ⟨w,e⟩
      simp [reject,Formula.eval] at e
    · exact fun h => ⟨_,k,h⟩

theorem sentence_sat {n : ℕ} (t : Formula (Fin n)) :
    sat (sentence t) ↔ ∃ w,t.eval w := by
  rw [sat_iff,input_ok (⟨n,t⟩ : Input)]

theorem input_length (x : Word) : inputLength (parse x).2 ≤ x.length+2 := by
  rcases parse_cases x with e|e
  · rw [e]
    change (Fintype.card (Fin 0) + 1) + 1 ≤ x.length + 2
    rw [Fintype.card_fin]
    omega
  · exact (sentence_size _).1.trans (by rw [e]; omega)

def surface (x : Word) : Table :=
  match readTable x with
  | some (a,[]) => a
  | _ => ⟨[],[]⟩

theorem surface_ok (a : Table) : surface (table a) = a := by
  have h := table_ok a []
  rw [List.append_nil] at h
  simp [surface,h]

theorem table_unfolds (a : Table) : unfolds (table a) ↔ a.unfolds := by
  constructor
  · rintro ⟨b,e,h⟩
    have z := congrArg surface e
    rw [surface_ok,surface_ok] at z
    exact z ▸ h
  · exact fun h => ⟨a,rfl,h⟩

def upper (x : Word) : Word := sentence (surface x).formula

theorem valid_of_restricted {x : Word} (p : restricted x) : valid x := by
  obtain ⟨a,rfl,q⟩ := p
  exact ⟨a,rfl,q.valid⟩

theorem upper_ok {x : Word} (p : valid x) :
    (unfolds x ↔ sat (upper x)) ∧
    (surface x).work ≤ Table.upperSteps 1*x.length^4 ∧
    (upper x).length ≤ 9*(Table.upperLength 1)^2*x.length^10 := by
  obtain ⟨a,rfl,h⟩ := p
  obtain ⟨_,w,l,e⟩ := Table.membership h
  rw [upper,surface_ok,table_unfolds,sentence_sat]
  have z := (table_length a).1
  refine ⟨e,w.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left z _)),?_⟩
  have b := l.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left z _))
  have d := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left b 2)
  rw [mul_pow,← pow_mul,← mul_assoc] at d
  exact (sentence_size _).2.trans d

end VertexDecision.Binary
