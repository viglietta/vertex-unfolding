import SingleCut.Walk

namespace SingleCut.Space
variable {α : Type}

inductive Trace (R : α → α → Prop) : α → α → List α → Prop where
  | stop (x : α) : Trace R x x []
  | cons {x y z : α} {xs : List α} : R x y → Trace R y z xs → Trace R x z (x :: xs)

section Traces
variable {R : α → α → Prop} {x y z : α} {xs : List α}

theorem Trace.suffix (p : Trace R x z xs) (nd : xs.Nodup) (h : y ∈ xs) :
    ∃ ys, Trace R y z ys ∧ ys.Nodup := by
  induction p with
  | stop => simp at h
  | cons e q ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact ⟨_, .cons e q, nd⟩
    · exact ih (List.nodup_cons.mp nd).2 hm

theorem simple (p : Reach R x z) : ∃ xs, Trace R x z xs ∧ xs.Nodup := by
  classical
  induction p with
  | refl => exact ⟨[], .stop _, by simp⟩
  | @step x y z e _ ih =>
    obtain ⟨ys,q,nd⟩ := ih
    by_cases hx : x ∈ ys
    · exact q.suffix nd hx
    · exact ⟨_, .cons e q, List.nodup_cons.mpr ⟨hx,nd⟩⟩

theorem short (decode : Nat → α) (bound : Nat)
    (cover : ∀ a, ∃ i < bound, decode i = a) (p : Reach R x z) :
    ∃ xs, Trace R x z xs ∧ xs.length ≤ bound := by
  obtain ⟨xs,q,nd⟩ := simple p
  have sub : xs ⊆ (List.range bound).map decode := by
    intro a _
    obtain ⟨i,hi,ha⟩ := cover a
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,ha⟩
  exact ⟨xs,q,by simpa using nd.length_le_of_subset sub⟩

theorem Trace.split (p : Trace R x z xs) (k : Nat) :
    ∃ y as bs, Trace R x y as ∧ Trace R y z bs ∧ as.length ≤ k ∧
      bs.length = xs.length - k := by
  induction p generalizing k with
  | stop => exact ⟨_,[],[],.stop _,.stop _,by simp,by simp⟩
  | cons e q ih =>
    cases k with
    | zero => exact ⟨_,[],_,.stop _,.cons e q,by simp,by simp⟩
    | succ k =>
      obtain ⟨y,as,bs,u,v,hu,hv⟩ := ih k
      exact ⟨y,_,bs,.cons e u,v,by simpa using hu,by simpa using hv⟩

end Traces

def scan (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | i+1 => if p i then true else scan p i

theorem scan_iff (p : Nat → Bool) (k : Nat) :
    scan p k = true ↔ ∃ i < k, p i = true := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan]
    by_cases hk : p k = true
    · exact iff_of_true (by simp [hk]) ⟨k, Nat.lt_succ_self _, hk⟩
    · rw [ite_eq_right hk, ih]
      constructor
      · rintro ⟨i,hi,h⟩
        exact ⟨i, by omega, h⟩
      · rintro ⟨i,hi,h⟩
        have hne : i ≠ k := by rintro rfl; exact hk h
        exact ⟨i, by omega, h⟩

variable [DecidableEq α]

def search (e : α → α → Bool) (decode : Nat → α) (bits : Nat) :
    Nat → α → α → Bool
  | 0, a, b => decide (a = b) || e a b
  | d+1, a, b => scan (fun i =>
      search e decode bits d a (decode i) && search e decode bits d (decode i) b)
      (2^bits)

def path (e : α → α → Bool) (decode : Nat → α) (bits : Nat) (a b : α) : Bool :=
  search e decode bits bits a b

theorem search_sound (e : α → α → Bool) (decode : Nat → α) (bits d : Nat)
    (a b : α) (h : search e decode bits d a b = true) :
    Reach (fun x y => e x y = true) a b := by
  induction d generalizing a b with
  | zero =>
    simp [search] at h
    rcases h with rfl | hed
    · exact .refl _
    · exact .single hed
  | succ d ih =>
    rw [search, scan_iff] at h
    obtain ⟨i,_,hi⟩ := h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hi
    exact (ih _ _ hl).trans (ih _ _ hr)

theorem search_complete (e : α → α → Bool) (decode : Nat → α) (bits : Nat)
    (cover : ∀ a, ∃ i < 2^bits, decode i = a) (d : Nat) {a b : α} {xs : List α}
    (p : Trace (fun x y => e x y = true) a b xs) (h : xs.length ≤ 2^d) :
    search e decode bits d a b = true := by
  induction d generalizing a b xs with
  | zero =>
    cases p with
    | stop => simp [search]
    | cons hed q =>
      cases q with
      | stop => simp [search,hed]
      | cons => simp at h
  | succ d ih =>
    obtain ⟨c,as,bs,p₁,p₂,hl,hr⟩ := p.split (2^d)
    obtain ⟨i,hi,heq⟩ := cover c
    rw [search, scan_iff]
    refine ⟨i,hi,?_⟩
    rw [heq]
    exact Bool.and_eq_true_iff.mpr ⟨ih p₁ hl, ih p₂ (by rw [Nat.pow_succ] at h; omega)⟩

theorem path_iff (e : α → α → Bool) (decode : Nat → α) (bits : Nat)
    (cover : ∀ a, ∃ i < 2^bits, decode i = a) (a b : α) :
    path e decode bits a b = true ↔ Reach (fun x y => e x y = true) a b := by
  refine ⟨search_sound e decode bits bits a b, ?_⟩
  intro p
  obtain ⟨xs,q,h⟩ := short decode (2^bits) cover p
  exact search_complete e decode bits cover bits q h

inductive Task (α : Type) where
  | run (d : Nat) (a b : α)
  | more (d k : Nat) (a b : α)
  | done (answer : Bool)

structure Frame (α : Type) where
  second : Bool
  d : Nat
  i : Nat
  a : α
  b : α

abbrev State (α : Type) := Task α × List (Frame α)

def next (e : α → α → Bool) (decode : Nat → α) (bits : Nat) : State α → State α
  | (.run 0 a b, ks) => (.done (decide (a = b) || e a b), ks)
  | (.run (d+1) a b, ks) => (.more d (2^bits) a b, ks)
  | (.more _ 0 _ _, ks) => (.done false, ks)
  | (.more d (i+1) a b, ks) => (.run d a (decode i), ⟨false,d,i,a,b⟩ :: ks)
  | (.done v, []) => (.done v, [])
  | (.done false, f :: ks) => (.more f.d f.i f.a f.b, ks)
  | (.done true, f :: ks) =>
    if f.second then (.done true, ks)
    else (.run f.d (decode f.i) f.b, {f with second := true} :: ks)

def Step (e : α → α → Bool) (decode : Nat → α) (bits : Nat) (s t : State α) : Prop :=
  next e decode bits s = t

theorem runs (e : α → α → Bool) (decode : Nat → α) (bits d : Nat)
    (a b : α) (ks : List (Frame α)) :
    Reach (Step e decode bits) (.run d a b, ks) (.done (search e decode bits d a b), ks) := by
  induction d generalizing a b ks with
  | zero =>
    rw [search]
    exact .single rfl
  | succ d ih =>
    rw [search]
    refine .step (b := (.more d (2^bits) a b, ks)) (by rfl) ?_
    generalize 2^bits = k
    induction k with
    | zero => rw [scan]; exact .single rfl
    | succ i loop =>
      refine .step (b := (.run d a (decode i), ⟨false,d,i,a,b⟩ :: ks)) (by rfl) ?_
      refine (ih _ _ _).trans ?_
      rw [scan]
      cases hl : search e decode bits d a (decode i) with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact .step rfl loop
      | true =>
        refine .step (b := (.run d (decode i) b, ⟨true,d,i,a,b⟩ :: ks)) (by rfl) ?_
        refine (ih _ _ _).trans ?_
        cases hr : search e decode bits d (decode i) b with
        | false =>
          simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          exact .step rfl loop
        | true =>
          simp only [Bool.true_and, ↓reduceIte]
          exact .single rfl

theorem execution (e : α → α → Bool) (decode : Nat → α) (bits : Nat)
    (cover : ∀ a, ∃ i < 2^bits, decode i = a) (a b : α) :
    ∃ ans, Reach (Step e decode bits) (.run bits a b, []) (.done ans, []) ∧
      (ans = true ↔ Reach (fun x y => e x y = true) a b) :=
  ⟨path e decode bits a b, runs e decode bits bits a b [], path_iff e decode bits cover a b⟩

inductive Fits (bits : Nat) : List (Frame α) → Nat → Prop where
  | empty : Fits bits [] bits
  | cons {ks : List (Frame α)} {f : Frame α} :
    Fits bits ks (f.d + 1) → f.i < 2^bits → Fits bits (f :: ks) f.d

omit [DecidableEq α] in
theorem Fits.depth {bits d : Nat} {ks : List (Frame α)} (fit : Fits bits ks d) :
    ks.length + d = bits := by
  induction fit with
  | empty => simp
  | cons _ _ ih => rw [List.length_cons]; omega

def Good (bits : Nat) : State α → Prop
  | (.run d _ _, ks) => Fits bits ks d
  | (.more d k _ _, ks) => Fits bits ks (d+1) ∧ k ≤ 2^bits
  | (.done _, ks) => ∃ d, Fits bits ks d

theorem good_next (e : α → α → Bool) (decode : Nat → α) (bits : Nat)
    (s : State α) (h : Good bits s) : Good bits (next e decode bits s) := by
  rcases s with ⟨task, ks⟩
  cases task with
  | run d a b =>
    cases d with
    | zero => exact ⟨0,h⟩
    | succ d => exact ⟨h, Nat.le_refl _⟩
  | more d k a b =>
    obtain ⟨fit,hk⟩ := h
    cases k with
    | zero => exact ⟨d+1,fit⟩
    | succ i =>
      exact Fits.cons (f := ⟨false,d,i,a,b⟩) fit hk
  | done v =>
    obtain ⟨d,fit⟩ := h
    cases fit with
    | empty => exact ⟨bits,.empty⟩
    | @cons ks f hk hi =>
      cases v with
      | false => exact ⟨hk, Nat.le_of_lt hi⟩
      | true =>
        simp only [next]
        split
        · exact ⟨_,hk⟩
        · exact Fits.cons (f := {f with second := true}) hk hi

theorem good_of_reach {e : α → α → Bool} {decode : Nat → α} {bits : Nat} {s t : State α}
    (p : Reach (Step e decode bits) s t) (h : Good bits s) : Good bits t := by
  induction p with
  | refl => exact h
  | step r _ ih =>
    apply ih
    rw [← show next e decode bits _ = _ from r]
    exact good_next e decode bits _ h

section Words
omit [DecidableEq α]

def frameCode (enc : α → Nat) : List (Frame α) → List Nat
  | [] => []
  | f :: ks => f.second.toNat :: f.d :: f.i :: enc f.a :: enc f.b :: frameCode enc ks

def code (enc : α → Nat) : State α → List Nat
  | (.run d a b, ks) => 0 :: d :: 0 :: enc a :: enc b :: frameCode enc ks
  | (.more d k a b, ks) => 1 :: d :: k :: enc a :: enc b :: frameCode enc ks
  | (.done v, ks) => 2 :: v.toNat :: 0 :: 0 :: 0 :: frameCode enc ks

def readFrames (decode : Nat → α) : List Nat → List (Frame α)
  | t :: d :: i :: x :: y :: rest =>
    ⟨t == 1,d,i,decode x,decode y⟩ :: readFrames decode rest
  | _ => []

def readCode (decode : Nat → α) : List Nat → State α
  | 0 :: d :: _ :: x :: y :: rest => (.run d (decode x) (decode y), readFrames decode rest)
  | 1 :: d :: k :: x :: y :: rest => (.more d k (decode x) (decode y), readFrames decode rest)
  | 2 :: v :: _ :: _ :: _ :: rest => (.done (v == 1), readFrames decode rest)
  | _ => (.done false, [])

theorem read_frames {enc : α → Nat} {decode : Nat → α}
    (inv : ∀ a, decode (enc a) = a) (ks : List (Frame α)) :
    readFrames decode (frameCode enc ks) = ks := by
  induction ks with
  | nil => rfl
  | cons f ks ih =>
    rcases f with ⟨u,d,i,a,b⟩
    cases u <;> simp [frameCode,readFrames,inv,ih]

theorem read_code {enc : α → Nat} {decode : Nat → α}
    (inv : ∀ a, decode (enc a) = a) (s : State α) :
    readCode decode (code enc s) = s := by
  rcases s with ⟨task, ks⟩
  cases task with
  | run | more => simp [code,readCode,inv,read_frames inv]
  | done v => cases v <;> simp [code,readCode,read_frames inv]

theorem frame_length (enc : α → Nat) (ks : List (Frame α)) :
    (frameCode enc ks).length = 5 * ks.length := by
  induction ks <;> simp [frameCode, *] <;> omega

theorem code_length (enc : α → Nat) (s : State α) :
    (code enc s).length = 5 * s.2.length + 5 := by
  rcases s with ⟨task, ks⟩
  cases task <;> simp [code,frame_length]

theorem frame_bounds {bits d : Nat} {ks : List (Frame α)} {enc : α → Nat}
    (bound : ∀ a, enc a < 2^bits) (fit : Fits bits ks d) :
    ∀ n ∈ frameCode enc ks, n < 2^(bits+2) := by
  induction fit with
  | empty => simp [frameCode]
  | @cons ks f hf hi ih =>
    have hh := hf.depth
    have hb := Nat.lt_two_pow_self (n := bits)
    have hv : f.second.toNat ≤ 1 := by cases f.second <;> decide
    have ha := bound f.a
    have hq := bound f.b
    intro n hn
    simp only [frameCode,List.mem_cons] at hn
    rw [Nat.pow_add] at ih ⊢
    rcases hn with rfl|rfl|rfl|rfl|rfl|hm
    all_goals first | exact ih _ hm | omega

theorem code_bounds {bits : Nat} {enc : α → Nat} {s : State α}
    (bound : ∀ a, enc a < 2^bits) (good : Good bits s) :
    (code enc s).length ≤ 5 * (bits+1) ∧ ∀ n ∈ code enc s, n < 2^(bits+2) := by
  rcases s with ⟨task, ks⟩
  have fit : ∃ d, Fits bits ks d := by
    cases task with
    | run d a b => exact ⟨d,good⟩
    | more d k a b => exact ⟨d+1,good.1⟩
    | done v => exact good
  obtain ⟨d,hf⟩ := fit
  have hdepth := hf.depth
  constructor
  · rw [code_length]
    simp only
    omega
  have ih := frame_bounds bound hf
  have hb := Nat.lt_two_pow_self (n := bits)
  intro n hn
  rw [Nat.pow_add] at ih ⊢
  cases task with
  | run d a b =>
    have hh := (show Fits bits ks d from good).depth
    have ha := bound a
    have hq := bound b
    simp only [code,List.mem_cons] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|hm
    all_goals first | exact ih _ hm | omega
  | more d k a b =>
    have hh := good.1.depth
    have hk := good.2
    have ha := bound a
    have hq := bound b
    simp only [code,List.mem_cons] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|hm
    all_goals first | exact ih _ hm | omega
  | done v =>
    have hv : v.toNat ≤ 1 := by cases v <;> decide
    simp only [code,List.mem_cons] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|hm
    all_goals first | exact ih _ hm | omega

end Words

theorem workspace (e : α → α → Bool) (decode : Nat → α) (bits : Nat)
    (enc : α → Nat) (bound : ∀ a, enc a < 2^bits)
    (a b : α) (s : State α) (p : Reach (Step e decode bits) (.run bits a b, []) s) :
    (code enc s).length * (bits+2) ≤ 5 * (bits+1) * (bits+2) ∧
    ∀ n ∈ code enc s, n < 2^(bits+2) := by
  obtain ⟨hlen,hw⟩ := code_bounds bound (good_of_reach p Fits.empty)
  exact ⟨Nat.mul_le_mul_right _ hlen, hw⟩

end SingleCut.Space
