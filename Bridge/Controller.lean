import SingleCut.Decision

namespace Bridge.Controller
open SingleCut SingleCut.Space SingleCut.Masks

abbrev Word := List Bool

def field : Nat → Nat → Word
  | 0, _ => []
  | n+1, x => (x % 2 == 1) :: field n (x / 2)

def value : Word → Nat
  | [] => 0
  | b :: w => b.toNat + 2 * value w

theorem length_field (n x : Nat) : (field n x).length = n := by
  induction n generalizing x <;> simp [field, *]

theorem value_field (n x : Nat) (lt : x < 2^n) : value (field n x) = x := by
  induction n generalizing x with
  | zero => simp [field,value]; omega
  | succ n ih =>
    rw [Nat.pow_succ] at lt
    rw [field,value,ih _ (by omega)]
    have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases h with h|h <;> simp [h] <;> omega

theorem value_bound (w : Word) : value w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [value,List.length_cons,Nat.pow_succ]
    have := b.toNat_le
    omega

def readFields : Nat → Nat → Word → List Nat
  | 0, _, _ => []
  | k+1, n, w => if w.isEmpty then [] else
      value (w.take n) :: readFields k n (w.drop n)

theorem readFields_length (k n : Nat) (w : Word) :
    (readFields k n w).length ≤ k := by
  induction k generalizing w with
  | zero => simp [readFields]
  | succ k ih =>
    rw [readFields]
    split
    · simp
    · simpa using ih (w.drop n)

theorem readFields_bound (k n : Nat) (w : Word) :
    ∀ i ∈ readFields k n w, i < 2^n := by
  induction k generalizing w with
  | zero => simp [readFields]
  | succ k ih =>
    rw [readFields]
    split
    · simp
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact Nat.lt_of_lt_of_le (value_bound _)
          (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
      · exact ih _ i hi

theorem readFields_flatMap {n : Nat} (pos : 0 < n) (xs : List Nat) (k : Nat)
    (len : xs.length ≤ k) (lt : ∀ x ∈ xs, x < 2^n) :
    readFields k n (xs.flatMap (field n)) = xs := by
  induction xs generalizing k with
  | nil => cases k <;> simp [readFields]
  | cons x xs ih =>
    cases k with
    | zero => simp at len
    | succ k =>
      have ht : (field n x ++ xs.flatMap (field n)).take n = field n x := by
        simpa only [length_field] using
          (List.take_left (l₁ := field n x) (l₂ := xs.flatMap (field n)))
      have hd : (field n x ++ xs.flatMap (field n)).drop n = xs.flatMap (field n) := by
        simpa only [length_field] using
          (List.drop_left (l₁ := field n x) (l₂ := xs.flatMap (field n)))
      have ne : (field n x ++ xs.flatMap (field n)).isEmpty = false := by
        cases n with
        | zero => omega
        | succ => rfl
      rw [List.flatMap_cons, readFields, ne, ite_eq_right (by decide), ht, hd,
        value_field n x (lt x (by simp)), ih k (by simpa using len)
          (fun i hi => lt i (List.mem_cons_of_mem _ hi))]

variable {m : Nat}

def encode (s : State (Mask m)) : Word := (code (pack m) s).flatMap (field (m+2))

theorem length_encode (s : State (Mask m)) :
    (encode s).length = (code (pack m) s).length * (m+2) := by
  unfold encode
  generalize code (pack m) s = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append, length_field, ih, List.length_cons,
      Nat.succ_mul,Nat.add_comm]

def front (m : Nat) (w : Word) : State (Mask m) :=
  let s := readCode (decode m) (readFields 10 (m+2) w)
  (s.1, s.2.take 1)

theorem front_encode (s : State (Mask m)) (small : s.2.length ≤ 1)
    (bound : ∀ x ∈ code (pack m) s, x < 2^(m+2)) :
    front m (encode s) = s := by
  have len : (code (pack m) s).length ≤ 10 := by rw [code_length]; omega
  simp only [front, encode, readFields_flatMap (by omega) _ _ len bound,
    read_code (decode_pack m), List.take_of_length_le small]

def request (m : Nat) (w : Word) : Option (Mask m × Mask m) :=
  match (front m w).1 with
  | .run 0 a b => some (a,b)
  | _ => none

def answer (e : Mask m → Mask m → Bool) : Option (Mask m × Mask m) → Bool
  | none => false
  | some (a,b) => e a b

def resume (m : Nat) (w : Word) (result : Bool) : Word :=
  encode (Space.next (fun _ _ => result) (decode m) m (front m w))

def rewriteBlock (e : Mask m → Mask m → Bool) (w : Word) : Word :=
  resume m w (answer e (request m w))

def step (e : Mask m → Mask m → Bool) (w : Word) : Word :=
  rewriteBlock e (w.take (10*(m+2))) ++ w.drop (10*(m+2))

def Step (e : Mask m → Mask m → Bool) (w v : Word) : Prop := step e w = v

theorem rewriteBlock_eq (e : Mask m → Mask m → Bool) (w : Word) :
    rewriteBlock e w = encode (Space.next e (decode m) m (front m w)) := by
  unfold rewriteBlock request resume
  generalize front m w = s
  rcases s with ⟨t,ks⟩
  cases t with
  | run d => cases d <;> rfl
  | more _ k => cases k <;> rfl
  | done v =>
    cases ks with
    | nil => rfl
    | cons f ks => cases v <;> rfl

theorem resume_length (m : Nat) (w : Word) (result : Bool) :
    (resume m w result).length ≤ 15*(m+2) := by
  have small : (front m w).2.length ≤ 1 := List.length_take_le _ _
  unfold resume
  rw [length_encode, code_length]
  apply Nat.mul_le_mul_right
  generalize front m w = s at *
  rcases s with ⟨t,ks⟩
  change ks.length ≤ 1 at small
  cases t with
  | run d => cases d <;> simp [Space.next] <;> omega
  | more _ k => cases k <;> simp [Space.next] <;> omega
  | done v =>
    cases ks with
    | nil => simp [Space.next]
    | cons f ks =>
      rw [List.length_cons] at small
      cases v
      · simp [Space.next]; omega
      · simp only [Space.next]
        split <;> simp <;> omega

theorem locality (e : Mask m → Mask m → Bool) (u tail : Word)
    (len : u.length = 10*(m+2)) :
    step e (u ++ tail) = rewriteBlock e u ++ tail := by
  unfold step
  rw [← len, List.take_left, List.drop_left]

theorem short_step (e : Mask m → Mask m → Bool) (w : Word)
    (len : w.length ≤ 10*(m+2)) : step e w = rewriteBlock e w := by
  rw [step, List.take_of_length_le len, List.drop_eq_nil_of_le len, List.append_nil]

theorem buffers (e : Mask m → Mask m → Bool) (w : Word) :
    let u := w.take (10*(m+2))
    u.length + (rewriteBlock e u).length ≤ 25*(m+2) := by
  have small := List.length_take_le (10*(m+2)) w
  have out : (rewriteBlock e (w.take (10*(m+2)))).length ≤ 15*(m+2) :=
    resume_length _ _ _
  dsimp only
  omega

private theorem code_append (t : Space.Task (Mask m)) (ks rest : List (Frame (Mask m))) :
    code (pack m) (t,ks ++ rest) = code (pack m) (t,ks) ++ frameCode (pack m) rest := by
  have hf : frameCode (pack m) (ks ++ rest) =
      frameCode (pack m) ks ++ frameCode (pack m) rest := by
    induction ks <;> simp [frameCode, *]
  cases t <;> simp [code,hf]

private theorem next_append (e : Mask m → Mask m → Bool) (t : Space.Task (Mask m))
    (f : Frame (Mask m)) (ks : List (Frame (Mask m))) :
    code (pack m) (Space.next e (decode m) m (t,f :: ks)) =
      code (pack m) (Space.next e (decode m) m (t,[f])) ++ frameCode (pack m) ks := by
  cases t with
  | run d => cases d <;> rfl
  | more _ k => cases k <;> rfl
  | done v =>
    cases v
    · rfl
    · simp only [Space.next]
      split <;> rfl

theorem simulate (e : Mask m → Mask m → Bool) (s : State (Mask m)) (good : Good m s) :
    step e (encode s) = encode (Space.next e (decode m) m s) := by
  have bound := (code_bounds (pack_bound m) good).2
  rcases s with ⟨t,ks⟩
  cases ks with
  | nil =>
    have len : (encode (t,[])).length ≤ 10*(m+2) := by
      rw [length_encode,code_length]
      exact Nat.mul_le_mul_right _ (by simp)
    rw [short_step _ _ len, rewriteBlock_eq, front_encode _ (by simp) bound]
  | cons f ks =>
    have front_bound : ∀ x ∈ code (pack m) (t,[f]), x < 2^(m+2) := by
      intro x hx
      apply bound
      rw [show f :: ks = [f] ++ ks from rfl, code_append]
      exact List.mem_append_left _ hx
    have len : (encode (t,[f])).length = 10*(m+2) := by
      rw [length_encode,code_length]
      rfl
    have h : encode (t,f :: ks) =
        encode (t,[f]) ++ (frameCode (pack m) ks).flatMap (field (m+2)) := by
      unfold encode
      rw [show f :: ks = [f] ++ ks from rfl, code_append,List.flatMap_append]
    rw [h, locality _ _ _ len, rewriteBlock_eq, front_encode _ (by simp) front_bound]
    unfold encode
    rw [next_append e t f ks,List.flatMap_append]

variable {e : Mask m → Mask m → Bool} {s t : State (Mask m)} {w : Word}

theorem forward (good : Good m s) (p : Reach (Space.Step e (decode m) m) s t) :
    Reach (Step e) (encode s) (encode t) := by
  induction p with
  | refl => exact .refl _
  | step h _ ih =>
    unfold Space.Step at h
    subst_vars
    exact .step (simulate e _ good) (ih (good_next _ _ _ _ good))

theorem backward (good : Good m s) (p : Reach (Step e) (encode s) w) :
    ∃ t, Reach (Space.Step e (decode m) m) s t ∧ w = encode t := by
  generalize h : encode s = u at p
  induction p generalizing s with
  | refl => exact ⟨_, .refl _, h.symm⟩
  | step hstep _ ih =>
    have h' := (simulate e s good).symm.trans ((congrArg (step e) h).trans hstep)
    obtain ⟨t,reach,eq⟩ := ih (good_next e (decode m) m s good) h'
    exact ⟨t,.step rfl reach,eq⟩

theorem workspace (good : Good m s) (p : Reach (Step e) (encode s) w) :
    w.length ≤ 5*(m+1)*(m+2) := by
  obtain ⟨t,reach,rfl⟩ := backward good p
  rw [length_encode]
  exact Nat.mul_le_mul_right _ (code_bounds (pack_bound m) (good_of_reach reach good)).1

theorem storage (good : Good m s) (p : Reach (Step e) (encode s) w) :
    let u := w.take (10*(m+2))
    w.length + (u.length + (rewriteBlock e u).length) ≤
      5*(m+1)*(m+2) + 25*(m+2) :=
  Nat.add_le_add (workspace good p) (buffers e w)

theorem returns (valid : Mask m → Bool) (a b : Mask m) :
    ∃ v : Bool,
      Reach (Step (edge valid)) (encode (Decision.start valid a b))
        (encode (m := m) (.done v, [])) ∧
      (v = true ↔ valid a = true ∧ valid b = true ∧ Reach (Masks.Step valid) a b) :=
  ⟨_,forward (Decision.start_good valid a b) (Decision.returns valid a b),
    Decision.decidePath_iff valid a b⟩

def halt (m : Nat) (w : Word) : Option Bool :=
  let u := w.take (5*(m+2)+1)
  if u = encode (m := m) (.done true, []) then some true
  else if u = encode (m := m) (.done false, []) then some false
  else none

private theorem take_done_iff (m : Nat) (w : Word) (v : Bool) :
    w.take (5*(m+2)+1) = encode (m := m) (.done v, []) ↔
      w = encode (m := m) (.done v, []) := by
  have len : (encode (m := m) (.done v, [])).length = 5*(m+2) := by
    rw [length_encode,code_length]
    rfl
  constructor
  · intro h
    have l := congrArg List.length h
    rw [List.length_take,len] at l
    rwa [List.take_of_length_le (by omega)] at h
  · rintro rfl
    exact List.take_of_length_le (by omega)

private theorem distinct (m : Nat) :
    encode (m := m) (.done false, []) ≠ encode (m := m) (.done true, []) := by
  have back (b : Bool) :
      front m (encode (m := m) (.done b, [])) = (.done b, []) :=
    front_encode _ (by simp)
      (code_bounds (pack_bound m) (show Good m (.done b, []) from ⟨m,Fits.empty⟩)).2
  intro h
  have eq := congrArg (front m) h
  rw [back,back] at eq
  cases eq

theorem halt_iff {v : Bool} :
    halt m w = some v ↔ w = encode (m := m) (.done v, []) := by
  simp only [halt,take_done_iff]
  split
  · next eq =>
      subst w
      cases v <;> simp [Ne.symm (distinct m)]
  · next ne =>
      split
      · next eq =>
          subst w
          cases v <;> simp [distinct m]
      · next ne' =>
          cases v <;> simp [ne,ne']

theorem stationary (e : Mask m → Mask m → Bool) {v : Bool} (h : halt m w = some v) :
    step e w = w := by
  rw [halt_iff.mp h]
  exact simulate e _ (show Good m (.done v, []) from ⟨m,Fits.empty⟩)

private theorem after_halt {u : Word} {a : Bool}
    (p : Reach (Step e) u w) (h : halt m u = some a) : halt m w = some a := by
  induction p with
  | refl => exact h
  | step r _ ih =>
    apply ih
    rw [← show step e _ = _ from r, stationary e h]
    exact h

theorem unique {u z : Word} {a b : Bool} (p : Reach (Step e) u w) (q : Reach (Step e) u z)
    (ha : halt m w = some a) (hb : halt m z = some b) : a = b := by
  induction p with
  | refl => exact Option.some.inj ((after_halt q ha).symm.trans hb)
  | step r tail ih =>
    cases q with
    | refl => exact Option.some.inj (ha.symm.trans (after_halt (.step r tail) hb))
    | step r' q =>
      have eq := (show step e _ = _ from r).symm.trans r'
      subst_vars
      exact ih q ha

end Bridge.Controller
