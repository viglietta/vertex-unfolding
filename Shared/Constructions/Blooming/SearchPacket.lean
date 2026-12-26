import Blooming.SearchCodes

namespace Bloom.Search.Binary
open Bridge
variable {n : Nat}

def natural (k : Nat) := unary k.log2 ++ Controller.field (k.log2+1) k

theorem natural_length (k : Nat) : (natural k).length = 2*(k.log2+1) := by
  rw [natural,List.length_append,unary_length,Controller.length_field]
  omega

theorem natural_read (a b : Nat) (x y : Word) (h : natural a ++ x = natural b ++ y) :
    a = b ∧ x = y := by
  simp only [natural,List.append_assoc,unary_read] at h
  obtain ⟨hh,eq⟩ := h
  obtain ⟨bits,r⟩ := List.append_inj eq (by rw [Controller.length_field,Controller.length_field,hh])
  have p := congrArg Controller.value bits
  rw [Controller.value_field _ a Nat.lt_log2_self,
    Controller.value_field _ b Nat.lt_log2_self] at p
  exact ⟨p,r⟩

def rational (a : ℚ) : Word :=
  decide (a.num < 0) :: (natural a.num.natAbs ++ natural a.den)

theorem rational_read (a b : ℚ) (x y : Word) (h : rational a ++ x = rational b ++ y) :
    a = b ∧ x = y := by
  simp only [rational,List.cons_append,List.append_assoc,List.cons.injEq] at h
  obtain ⟨e,q⟩ := h
  obtain ⟨abs,p⟩ := natural_read _ _ _ _ q
  obtain ⟨den,r⟩ := natural_read _ _ _ _ p
  have sign : a.num < 0 ↔ b.num < 0 := by simpa using e
  exact ⟨Rat.ext (by omega) den,r⟩

def fields (n : Nat) : List (Param n) :=
  ((List.finRange (n+1)).product (List.finRange 3)).map Sum.inl ++
  (List.finRange (n+1)).map (fun f => .inr (.inl f)) ++
  ((List.finRange n).product (List.finRange 3)).map (fun p => .inr (.inr p))

theorem mem_fields (p : Param n) : p ∈ fields n := by
  rcases p with ⟨_,_⟩ | (_|⟨_,_⟩) <;> simp [fields]

def values (d : Table n) (ps : List (Param n)) :=
  ps.flatMap fun p => rational (d p)

theorem values_read (d e : Table n) (ps : List (Param n)) (x y : Word)
    (h : values d ps ++ x = values e ps ++ y) :
    (∀ p ∈ ps, d p = e p) ∧ x = y := by
  induction ps with
  | nil => exact ⟨by simp,h⟩
  | cons p ps ih =>
    simp only [values,List.flatMap_cons,List.append_assoc] at h
    obtain ⟨first,u⟩ := rational_read _ _ _ _ h
    obtain ⟨tail,last⟩ := ih u
    exact ⟨fun q hq => by rcases List.mem_cons.mp hq with rfl|m; exact first; exact tail q m,last⟩

def header (d : Table n) := unary n ++ values d (fields n)
def question (d : Table n) (bs : Block n) := header d ++ block bs

theorem word_inj (d e : Table n) (a b : Block n) (h : question d a = question e b) :
    d = e ∧ a = b := by
  unfold question header at h
  simp only [List.append_assoc, unary_read, true_and] at h
  obtain ⟨tab,expr⟩ := values_read _ _ _ _ _ h
  exact ⟨funext fun p => tab p (mem_fields _),block_inj expr⟩

def Language (w : Word) : Prop :=
  ∃ (n : Nat) (d : Table n) (bs : Block n), question d bs = w ∧ Feasible d bs

theorem language_iff (d : Table n) (bs : Block n) :
    Language (question d bs) ↔ Feasible d bs := by
  constructor
  · rintro ⟨k,e,cs,eq,h⟩
    have same : k = n := (unary_read k n (values e (fields k) ++ block cs)
      (values d (fields n) ++ block bs)).mp (by
        simpa only [question,header,List.append_assoc] using eq) |>.1
    subst k
    obtain ⟨rfl,rfl⟩ := word_inj e d cs bs eq
    exact h
  · exact fun h => ⟨n,d,bs,rfl,h⟩

def input (r : Packet n) :=
  header r.data ++ (List.finRange n).flatMap (fun i => unary (r.tree.parent i).val)

theorem header_bound (r : Packet n) :
    n ≤ (header r.data).length ∧ (header r.data).length ≤ (input r).length := by
  simp only [input,header,List.length_append,unary_length]; omega

def queryLimit (l : Nat) := l + (1090*l+170)*(13*l+18)

theorem size (r : Packet n) (m : Mode) (s : Pose n) (i : Fin n)
    (b : Block n) (hb : b ∈ query r.tree m s i) :
    (question r.data b).length ≤ queryLimit (input r).length := by
  obtain ⟨f,g,rfl⟩ := (query_mem ..).mp hb
  have h := branch_cost r.tree m s i f g
  obtain ⟨a,e⟩ := header_bound r
  rw [question,List.length_append]
  exact Nat.add_le_add e (Nat.le_trans (block_cost _) (Nat.mul_le_mul (by omega) (by omega)))

end Bloom.Search.Binary
