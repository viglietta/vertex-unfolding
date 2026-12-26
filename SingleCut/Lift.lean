import SingleCut.Walk

namespace SingleCut.Column

inductive Seat where
  | p | vacantQ | vacantP | q
  deriving DecidableEq, Repr

open Seat

inductive Turn : Seat → Seat → Prop where
  | drop : Turn p vacantQ
  | transfer : Turn vacantQ vacantP
  | insert : Turn vacantP q
  | back {a b : Seat} : Turn a b → Turn b a

variable {ι J S : Type}

structure Hardware (ι J : Type) where
  B : Nat
  U : Nat
  labels : List (ι × Bool)
  items : List J
  discount : ι × Bool → Nat
  wt : J → Nat
  cover : ∀ l, l ∈ labels
  unique : labels.Nodup
  allItems : ∀ j, j ∈ items
  large : ∀ l, (items.map wt).sum ≤ discount l
  small : ∀ l, discount l + (items.map wt).sum ≤ B

abbrev Seats (ι : Type) := (ι × Bool) → Seat
abbrev Switches (J : Type) := J → Bool

def choose (x : ι → Bool) : Seats ι := fun l => if x l.1 = l.2 then p else q

def cost (b w : Nat) : Seat → Nat
  | p => b
  | q => b - w
  | _ => 0

variable (h : Hardware ι J)
def base (a : Seats ι) := (h.labels.map fun l => cost h.B (h.discount l) (a l)).sum
def extra (j : Switches J) := (h.items.map fun k => if j k then h.wt k else 0).sum

def Fits (a : Seats ι) (j : Switches J) : Prop :=
  base h a + extra h j ≤ h.U ∧ h.U ≤ base h a + extra h j + h.B

noncomputable def Alter {A B : Type} (f : A → B) (a : A) (v : B) : A → B := by
  classical
  exact fun x => if x = a then v else f x

@[simp] theorem alter_at {A B : Type} (f : A → B) (a : A) (v : B) :
    Alter f a v a = v := by simp [Alter]

theorem alter_other {A B : Type} {a x : A} (f : A → B) (v : B) (hne : x ≠ a) :
    Alter f a v x = f x := by simp [Alter,hne]

structure Realizes (step : S → S → Prop) (place : Seats ι → Switches J → S) : Prop where
  turn : ∀ {a b : Seats ι} {j : Switches J} {l}, Fits h a j → Fits h b j →
    Turn (a l) (b l) → (∀ k, k ≠ l → a k = b k) → step (place a j) (place b j)
  toggle : ∀ {a : Seats ι} {i j : Switches J} {l}, Fits h a i → Fits h a j →
    i l ≠ j l → (∀ k, k ≠ l → i k = j k) → step (place a i) (place a j)

theorem extra_le (j : Switches J) : extra h j ≤ (h.items.map h.wt).sum := by
  unfold extra
  induction h.items with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ ih
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _

private theorem sum_replace {A : Type} {xs : List A} (u : A) (f g : A → Nat)
    (mem : u ∈ xs) (nd : xs.Nodup) (same : ∀ v, v ≠ u → f v = g v) :
    (xs.map f).sum + g u = (xs.map g).sum + f u := by
  induction xs with
  | nil => simp at mem
  | cons v vs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.sum_cons]
    by_cases eq : v = u
    · subst v
      have e : vs.map f = vs.map g :=
        List.map_congr_left fun a ha => same a (by rintro rfl; exact fresh ha)
      rw [e]
      omega
    · have hin := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      specialize ih hin nd
      rw [same v eq]
      omega

theorem base_alter (a : Seats ι) (l : ι × Bool) (s : Seat) :
    base h (Alter a l s) + cost h.B (h.discount l) (a l) =
      base h a + cost h.B (h.discount l) s := by
  have z := sum_replace l (fun u => cost h.B (h.discount u) (Alter a l s u))
    (fun u => cost h.B (h.discount u) (a u)) (h.cover l) h.unique
    (by intro v hv; rw [alter_other _ _ hv])
  simpa only [alter_at,base] using z

variable {h} {step : S → S → Prop} {place : Seats ι → Switches J → S}

theorem Realizes.unset (r : Realizes h step place) {a : Seats ι} {j : Switches J}
    {l : ι × Bool} (top : base h a + extra h j = h.U) (start : a l = p) :
    Reach step (place a j) (place (Alter a l q) j) ∧
    ∀ k, Fits h (Alter a l q) k := by
  have old : Fits h a j := by unfold Fits; omega
  have e1 := base_alter h a l vacantQ
  have e2 := base_alter h a l vacantP
  have e3 := base_alter h a l q
  simp only [start, cost] at e1 e2 e3
  have f1 : Fits h (Alter a l vacantQ) j := by unfold Fits; omega
  have f2 : Fits h (Alter a l vacantP) j := by unfold Fits; omega
  have f3 : ∀ k, Fits h (Alter a l q) k := by
    intro k
    have m := h.large l
    have n := h.small l
    have hi := extra_le h j
    have hk := extra_le h k
    unfold Fits
    omega
  refine ⟨?_, f3⟩
  have e := r.turn (l := l) old f1 (by rw [start, alter_at]; exact .drop)
    (fun k hk => (alter_other a _ hk).symm)
  have d := r.turn (l := l) f1 f2 (by simp only [alter_at]; exact .transfer)
    (by intro k hk; rw [alter_other _ _ hk, alter_other _ _ hk])
  have c := r.turn (l := l) f2 (f3 j) (by simp only [alter_at]; exact .insert)
    (by intro k hk; rw [alter_other _ _ hk, alter_other _ _ hk])
  exact .step e (.step d (.single c))

theorem Realizes.sweep (r : Realizes h step place) {a : Seats ι}
    (allFit : ∀ k, Fits h a k) (u v : Switches J) :
    Reach step (place a u) (place a v) := by
  suffices aux : ∀ xs : List J, ∀ w : Switches J, (∀ i, i ∉ xs → w i = v i) →
      Reach step (place a w) (place a v) from aux h.items u (fun i n => (n (h.allItems i)).elim)
  intro xs
  induction xs with
  | nil =>
    intro w agree
    have e : w = v := funext fun i => agree i (by simp)
    rw [e]
    exact .refl _
  | cons i xs ih =>
    intro w agree
    by_cases eq : w i = v i
    · apply ih
      intro k nk
      by_cases e : k = i
      · exact e.symm ▸ eq
      · exact agree k (by simp [e,nk])
    · let w' := Alter w i (v i)
      have s := r.toggle (l := i) (allFit w) (allFit w')
        (by simpa [w'] using eq) (fun k hk => (alter_other w _ hk).symm)
      apply Reach.step s
      apply ih
      intro k nk
      by_cases e : k = i
      · subst k; exact alter_at w i (v i)
      · rw [show w' k = w k from alter_other _ _ e]
        exact agree k (by simp [e,nk])

theorem Realizes.flip (r : Realizes h step place)
    (sym : ∀ {s t}, step s t → step t s) {legal : (ι → Bool) → Prop}
    {x y : ι → Bool} {u v : Switches J}
    (hx : base h (choose x) + extra h u = h.U)
    (hy : base h (choose y) + extra h v = h.U) (f : Flip legal x y) :
    Reach step (place (choose x) u) (place (choose y) v) := by
  obtain ⟨_, _, i, _, same⟩ := f
  obtain ⟨left, safe⟩ := r.unset (l := (i, x i)) hx (by simp [choose])
  obtain ⟨right, _⟩ := r.unset (l := (i, y i)) hy (by simp [choose])
  have mid : Alter (choose x) (i,x i) q = Alter (choose y) (i,y i) q := by
    funext ⟨j,b⟩
    by_cases eq : j = i
    · subst j
      simp only [Alter, Prod.mk.injEq, true_and, choose]
      cases b <;> cases ex : x i <;> cases ey : y i <;> simp
    · simp [Alter,choose,eq,same j eq]
  rw [← mid] at right
  exact left.trans ((r.sweep safe u v).trans (right.reverse sym))

end SingleCut.Column
