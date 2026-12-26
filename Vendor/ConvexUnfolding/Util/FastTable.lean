module

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Indexed tables for kernel evaluation

The kernel evaluates a lookup `l.getD i d` in a literal list by walking `i` list cells.
A `FastTable.Tree` stores the same entries in a balanced binary tree keyed by position, so a
lookup takes a number of steps logarithmic in the length.

* `get d t i` is the lookup, written with the recursor of `Tree` so that the kernel reduces it
  directly (`getImpl` is the compiled version).
* `ofList l` builds the tree of a list, and `get_ofList` states `get d (ofList l) i = l.getD i d`.
* `lk2 d T i` looks up position `i` in a list of chunks of length 64, and `lk2_ofChunks` relates it
  to `(t.getD (i/64) []).getD (i%64) d`.

A data module states its tree as a literal and proves that it equals `ofList …` of the list it
replaces, by one kernel evaluation.
-/

@[expose] public section

namespace FastTable

/-- A binary tree of entries keyed by position. `l k a` holds the entry at position `k`;
`n m x y` holds positions below `m` in `x` and the others in `y`. -/
inductive Tree (α : Type) where
  | e : Tree α
  | l (k : Nat) (a : α) : Tree α
  | n (m : Nat) (x y : Tree α) : Tree α
  deriving DecidableEq

/-- Compiled lookup. -/
def getImpl {α : Type} (d : α) : Tree α → Nat → α
  | .e, _ => d
  | .l k a, i => if i = k then a else d
  | .n m x y, i => if i < m then getImpl d x i else getImpl d y i

/-- Lookup at position `i`, with default `d`. -/
@[implemented_by getImpl]
def get {α : Type} (d : α) (t : Tree α) : Nat → α :=
  Tree.rec (motive := fun _ => Nat → α) (fun _ => d)
    (fun k a i => Bool.rec (motive := fun _ => α) d a (Nat.beq i k))
    (fun m _ _ hx hy i => Bool.rec (motive := fun _ => α) (hx i) (hy i) (Nat.ble m i)) t

theorem get_e {α : Type} (d : α) (i : Nat) : get d (Tree.e : Tree α) i = d := rfl

theorem get_l {α : Type} (d a : α) (k i : Nat) :
    get d (Tree.l k a) i = if i = k then a else d := by
  show Bool.rec (motive := fun _ => α) d a (Nat.beq i k) = _
  by_cases h : i = k
  · subst h; simp [Nat.beq_refl]
  · have : Nat.beq i k = false := Bool.eq_false_iff.mpr (fun hb => h (Nat.eq_of_beq_eq_true hb))
    simp [this, h]

theorem get_n {α : Type} (d : α) (m : Nat) (x y : Tree α) (i : Nat) :
    get d (Tree.n m x y) i = if i < m then get d x i else get d y i := by
  show Bool.rec (motive := fun _ => α) (get d x i) (get d y i) (Nat.ble m i) = _
  by_cases h : i < m
  · have : Nat.ble m i = false := Bool.eq_false_iff.mpr (fun hb => by
      have := Nat.le_of_ble_eq_true hb; omega)
    simp [this, h]
  · have : Nat.ble m i = true := Nat.ble_eq_true_of_le (by omega)
    simp [this, h]

/-- Build the tree of the entries of `l`, placed at positions `k, k+1, …`.
`f` bounds the depth. -/
def build {α : Type} : Nat → Nat → List α → Tree α
  | _, _, [] => .e
  | _, k, [a] => .l k a
  | 0, _, _ :: _ :: _ => .e
  | f + 1, k, a :: b :: r =>
      let l := a :: b :: r
      let h := l.length / 2
      .n (k + h) (build f k (l.take h)) (build f (k + h) (l.drop h))

theorem getD_eq {α : Type} (l : List α) (i : Nat) (d : α) : l.getD i d = (l[i]?).getD d := by
  simp [List.getD]

theorem single {α : Type} {d : α} {f : Nat} (a : α) (k i : Nat) (hk : k ≤ i) :
    get d (build f k [a]) i = [a].getD (i - k) d := by
  have hb : build f k [a] = Tree.l k a := by cases f <;> rfl
  rw [hb, get_l]
  by_cases h : i = k
  · subst h; simp
  · obtain ⟨j, hj⟩ : ∃ j, i - k = j + 1 := ⟨i - k - 1, by omega⟩
    simp [h, hj]

theorem get_build {α : Type} (d : α) :
    ∀ (f k : Nat) (l : List α) (i : Nat), l.length ≤ 2 ^ f → k ≤ i →
      get d (build f k l) i = l.getD (i - k) d := by
  intro f
  induction f with
  | zero =>
    intro k l i hl hk
    match l with
    | [] => simp [build, get_e]
    | [a] => exact single a k i hk
    | _ :: _ :: r => simp at hl
  | succ f ih =>
    intro k l i hl hk
    match l with
    | [] => simp [build, get_e]
    | [a] => exact single a k i hk
    | a :: b :: r =>
      have hlen : (a :: b :: r).length = r.length + 2 := by simp
      rw [show build (f + 1) k (a :: b :: r) =
          Tree.n (k + (r.length + 2) / 2) (build f k ((a :: b :: r).take ((r.length + 2) / 2)))
            (build f (k + (r.length + 2) / 2) ((a :: b :: r).drop ((r.length + 2) / 2))) from rfl,
        get_n]
      have hp : (2 : Nat) ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ]; omega
      rw [hlen, hp] at hl
      by_cases h : i < k + (r.length + 2) / 2
      · simp only [h, ↓reduceIte]
        rw [ih k _ i (by simp; omega) hk, getD_eq, getD_eq, List.getElem?_take]
        have : i - k < (r.length + 2) / 2 := by omega
        simp only [this, ↓reduceIte]
      · simp only [h, ↓reduceIte]
        rw [ih _ _ i (by simp; omega) (by omega), getD_eq, getD_eq, List.getElem?_drop]
        congr 2
        omega

/-- The tree of a list. -/
def ofList {α : Type} (l : List α) : Tree α := build l.length 0 l

theorem get_ofList {α : Type} (d : α) (l : List α) (i : Nat) : get d (ofList l) i = l.getD i d := by
  unfold ofList
  rw [get_build d l.length 0 l i (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.zero_le _)]
  simp

/-- Lookup in a table of chunks of 64 entries. -/
def lk2 {α : Type} (d : α) (T : Tree (Tree α)) (i : Nat) : α := get d (get .e T (i / 64)) (i % 64)

/-- The tree of a table of chunks. -/
def ofChunks {α : Type} (t : List (List α)) : Tree (Tree α) := ofList (t.map ofList)

theorem lk2_ofChunks {α : Type} (d : α) (t : List (List α)) (i : Nat) :
    lk2 d (ofChunks t) i = (t.getD (i / 64) []).getD (i % 64) d := by
  unfold lk2 ofChunks
  rw [get_ofList]
  have : (t.map ofList).getD (i / 64) Tree.e = ofList (t.getD (i / 64) []) := by
    rw [getD_eq, getD_eq, List.getElem?_map]
    cases t[i / 64]? <;> rfl
  rw [this, get_ofList]

/-- Lookup in a table of chunks of `c` entries. -/
def lkc {α : Type} (c : Nat) (d : α) (T : Tree (Tree α)) (i : Nat) : α :=
  get d (get .e T (i / c)) (i % c)

/-- The tree of an array of arrays. -/
def ofArrays {α : Type} (xs : Array (Array α)) : Tree (Tree α) :=
  ofList (xs.toList.map (fun a => ofList a.toList))

theorem lkc_ofArrays {α : Type} (c : Nat) (d : α) (xs : Array (Array α)) (i : Nat) :
    lkc c d (ofArrays xs) i = ((xs[i / c]?.getD #[])[i % c]?).getD d := by
  unfold lkc ofArrays
  rw [get_ofList]
  have : (xs.toList.map (fun a => ofList a.toList)).getD (i / c) Tree.e =
      ofList (xs[i / c]?.getD #[]).toList := by
    rw [getD_eq, List.getElem?_map, Array.getElem?_toList]
    cases xs[i / c]? <;> rfl
  rw [this, get_ofList, getD_eq, Array.getElem?_toList]

/-- Positional lookup in an array or a list. For an array, the lookup goes through the list
of the array: the kernel evaluates `a[i]?` on an array literal through `Fin`-indexed access
with proof terms at every step, while `ag a i` walks the list. -/
class Lookup (c : Type) (α : outParam Type) where
  get? : c → Nat → Option α

instance {α : Type} : Lookup (Array α) α := ⟨fun a i => get none (ofList (a.toList.map some)) i⟩
instance {α : Type} : Lookup (List α) α := ⟨fun l i => l[i]?⟩

def ag {c α : Type} [Lookup c α] (x : c) (i : Nat) : Option α := Lookup.get? x i

@[simp] theorem ag_array {α : Type} (a : Array α) (i : Nat) : ag a i = a[i]? := by
  show get none (ofList (a.toList.map some)) i = a[i]?
  rw [get_ofList, getD_eq, List.getElem?_map, Array.getElem?_toList]
  cases a[i]? <;> rfl

@[simp] theorem ag_list {α : Type} (l : List α) (i : Nat) : ag l i = l[i]? := rfl

/-- A function on `0, …, n-1` read from a tree: if one kernel evaluation confirms the tree's
entries, the function that looks up the tree below `n` equals `f`. -/
theorem tab_eq {α : Type} [DecidableEq α] (f : Nat → α) (n : Nat) (d : α) (T : Tree α)
    (h : (List.range n).all (fun i => decide (get d T i = f i)) = true) :
    (fun i => if i < n then get d T i else f i) = f := by
  funext i
  split
  · exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr ‹_›))
  · rfl

/-- A check over `List.range' a (m+n)` holds when it holds over the first `m` numbers and over
the following `n`. Certificates use this to split one kernel evaluation into several. -/
theorem join (f : Nat → Bool) (a m n : Nat) (h₁ : (List.range' a m).all f = true)
    (h₂ : (List.range' (a + m) n).all f = true) : (List.range' a (m + n)).all f = true := by
  rw [← List.range'_append_1, List.all_append, h₁, h₂]
  rfl

end FastTable
