import SingleCut.Digits

namespace SingleCut.Slots

open SingleCut.Marked
variable {ι : Type} {F : CNF ι} {ss : List Nat}

def shift (p : Nat × Nat) : Nat × Nat := (p.1 + 1, p.2)

def labels : CNF ι → List (Nat × Nat)
  | [] => []
  | C :: rest =>
    ((List.range (C.length - 1)).map fun k => (0,k)) ++ (labels rest).map shift

abbrev Item (F : CNF ι) := {p // p ∈ labels F}

def items (F : CNF ι) : List (Item F) := (labels F).attach

def weight (p : Item F) : Nat := 16 ^ p.val.1

def selected (j : Item F → Bool) : Nat :=
  ((items F).map fun k => if j k then weight k else 0).sum

theorem allItems (j : Item F) : j ∈ items F := List.mem_attach _ _

theorem labels_nodup (F : CNF ι) : (labels F).Nodup := by
  induction F with
  | nil => simp [labels]
  | cons C rest ih =>
    rw [labels, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ List.nodup_range
      exact fun h eq => h (congrArg Prod.snd eq)
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ ih
      intro a b h eq
      apply h
      have ha := congrArg Prod.fst eq
      have hb := congrArg Prod.snd eq
      exact Prod.ext (Nat.succ.inj ha) hb
    · intro a ha b hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      simp [shift]

theorem nodup (F : CNF ι) : (items F).Nodup := by
  have h := labels_nodup F
  have hh : ((items F).map Subtype.val).Nodup := by
    rw [items, List.attach_map_subtype_val]
    exact h
  exact List.Pairwise.imp (fun h eq => h (congrArg Subtype.val eq)) (List.pairwise_map.mp hh)

theorem weight_pos (p : Item F) : 0 < weight p := Nat.pow_pos (by decide)

def raw (xs : List (Nat × Nat)) (j : Nat × Nat → Bool) : Nat :=
  (xs.map fun a => if j a then 16 ^ a.1 else 0).sum

theorem selected_raw (F : CNF ι) (j : Nat × Nat → Bool) :
    selected (F := F) (fun p => j p.val) = raw (labels F) j := by
  have h := congrArg (fun xs => raw xs j) (List.attach_map_subtype_val (labels F))
  simp only [raw, List.map_map, Function.comp_def] at h
  exact h

def tally (n : Nat) (j : Nat → Bool) : Nat :=
  ((List.range n).map fun k => if j k then 1 else 0).sum

theorem tally_succ (n : Nat) (j : Nat → Bool) :
    tally (n+1) j = tally n j + (if j n then 1 else 0) := by
  simp [tally, List.range_succ]

theorem tally_le (n : Nat) (j : Nat → Bool) : tally n j ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [tally_succ]; split <;> omega

theorem tally_all (n : Nat) : tally n (fun _ => true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tally_succ, ih]; rfl

theorem tally_prefix (n s : Nat) : tally n (fun k => decide (k < s)) = min n s := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally_succ, ih]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem raw_shift (xs : List (Nat × Nat)) (j : Nat × Nat → Bool) :
    raw (xs.map shift) j = 16 * raw xs (fun p => j (shift p)) := by
  induction xs with
  | nil => simp [raw]
  | cons a xs ih =>
    simp only [raw, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Nat.mul_add]
    simp only [shift, Nat.pow_succ']
    split <;> simp_all

theorem raw_cons (C : Clause ι) (F : CNF ι) (j : Nat × Nat → Bool) :
    raw (labels (C :: F)) j =
      tally (C.length - 1) (fun k => j (0,k)) + 16 * raw (labels F) (fun p => j (shift p)) := by
  rw [← raw_shift]
  simp [labels, raw, tally, List.map_map, Function.comp_def]

theorem decode_raw (nonempty : ∀ C ∈ F, 0 < C.length) (j : Nat × Nat → Bool) :
    ∃ ss, Digits.Slack F ss ∧ raw (labels F) j = Digits.number ss 0 := by
  induction F generalizing j with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons C F ih =>
    have pos := nonempty C (by simp)
    obtain ⟨ds, hs, eq⟩ := ih (fun D h => nonempty D (List.mem_cons_of_mem C h))
      (fun p => j (shift p))
    let s := tally (C.length - 1) (fun k => j (0,k))
    have small : s ≤ C.length - 1 := tally_le _ _
    refine ⟨s :: ds, .cons (by omega) hs, ?_⟩
    rw [raw_cons, eq]
    rfl

theorem decode (nonempty : ∀ C ∈ F, 0 < C.length) (j : Item F → Bool) :
    ∃ ss, Digits.Slack F ss ∧ selected j = Digits.number ss 0 := by
  let j' : Nat × Nat → Bool := fun p => if h : p ∈ labels F then j ⟨p,h⟩ else false
  obtain ⟨ds, hs, eq⟩ := decode_raw nonempty j'
  have same : (fun p : Item F => j' p.val) = j := by
    funext p
    simp [j', p.property]
  exact ⟨ds, hs, by rw [← same, selected_raw, eq]⟩

def prefixRaw : List Nat → Nat × Nat → Bool
  | [], _ => false
  | s :: _, (0, k) => decide (k < s)
  | _ :: ds, (n+1, k) => prefixRaw ds (n,k)

def prefixBits (F : CNF ι) (ss : List Nat) (p : Item F) := prefixRaw ss p.val

theorem encode_raw (hs : Digits.Slack F ss) :
    raw (labels F) (prefixRaw ss) = Digits.number ss 0 := by
  induction hs with
  | nil => rfl
  | @cons C s F ds small _ ih =>
    rw [raw_cons]
    change tally (C.length - 1) (fun k => decide (k < s)) +
      16 * raw (labels F) (prefixRaw ds) = s + 16 * Digits.number ds 0
    rw [ih, tally_prefix, Nat.min_eq_right (by omega)]

theorem encode (hs : Digits.Slack F ss) :
    selected (prefixBits F ss) = Digits.number ss 0 :=
  (selected_raw F (prefixRaw ss)).trans (encode_raw hs)

theorem raw_total (F : CNF ι) :
    raw (labels F) (fun _ => true) = Digits.number (F.map (fun C => C.length - 1)) 0 := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    rw [raw_cons, tally_all, ih]
    rfl

theorem total (F : CNF ι) :
    ((items F).map weight).sum = Digits.number (F.map (fun C => C.length - 1)) 0 := by
  have h := (selected_raw F (fun _ => true)).trans (raw_total F)
  simpa only [selected, ite_true] using h

end SingleCut.Slots
