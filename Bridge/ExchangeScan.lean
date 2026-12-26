import Bridge.Binary

namespace Bridge.ExchangeScan
open Complexity SingleCut
open SingleCut.Masks (Mask)

inductive State where
  | clear | lost | added | both | reject
  deriving DecidableEq, Repr

def advance (s : State) (a b : Bool) : State :=
  match a, b with
  | false, false | true, true => s
  | true, false =>
    match s with
    | .clear => .lost
    | .added => .both
    | _ => .reject
  | false, true =>
    match s with
    | .clear => .added
    | .lost => .both
    | _ => .reject

def run : State → Word → Word → State
  | s, [], [] => s
  | s, a :: u, b :: v => run (advance s a b) u v
  | _, _, _ => .reject

def scan (a b : Word) : Bool := decide (run .clear a b = .both)

theorem append (s : State) (a b u v : Word) (width : a.length = b.length) :
    run s (a ++ u) (b ++ v) = run (run s a b) u v := by
  induction a generalizing s b with
  | nil =>
    cases b with
    | nil => rfl
    | cons => simp at width
  | cons i a ih =>
    cases b with
    | nil => simp at width
    | cons j b =>
      simp only [List.cons_append, run]
      exact ih _ b (by simpa using width)

theorem same_width {s : State} {a b : Word} (ok : run s a b = .both) :
    a.length = b.length := by
  induction a generalizing s b with
  | nil => cases b <;> simp_all [run]
  | cons i a ih =>
    cases b with
    | nil => simp [run] at ok
    | cons j b =>
      rw [run] at ok
      exact congrArg Nat.succ (ih ok)

variable {m : Nat}

def Exchange (a b : Mask m) : Prop :=
  ∃ i j, a i = true ∧ b i = false ∧ a j = false ∧ b j = true ∧
    ∀ k, k ≠ i → k ≠ j → a k = b k

private def Missing (p : Fin m → Prop) := ∀ i, ¬ p i
private def Once (p : Fin m → Prop) := ∃ i, p i ∧ ∀ j, p j → j = i
private def Loss (a b : Mask m) (i : Fin m) := a i = true ∧ b i = false

private def Remaining (s : State) (a b : Mask m) : Prop :=
  match s with
  | .clear => Once (Loss a b) ∧ Once (Loss b a)
  | .lost => Missing (Loss a b) ∧ Once (Loss b a)
  | .added => Once (Loss a b) ∧ Missing (Loss b a)
  | .both => Missing (Loss a b) ∧ Missing (Loss b a)
  | .reject => False

private theorem missing_succ (p : Fin (m+1) → Prop) :
    Missing p ↔ ¬p 0 ∧ Missing (fun i : Fin m => p i.succ) :=
  Fin.forall_fin_succ

private theorem once_succ (p : Fin (m+1) → Prop) :
    Once p ↔ (p 0 ∧ Missing (fun i : Fin m => p i.succ)) ∨
      (¬p 0 ∧ Once (fun i : Fin m => p i.succ)) := by
  constructor
  · rintro ⟨i, hi, uniq⟩
    cases i using Fin.cases with
    | zero =>
      exact .inl ⟨hi, fun j hj => j.succ_ne_zero (uniq j.succ hj)⟩
    | succ i =>
      exact .inr ⟨fun h => i.succ_ne_zero (uniq 0 h).symm,
        i, hi, fun j hj => Fin.succ_inj.mp (uniq j.succ hj)⟩
  · rintro (⟨h, clear⟩ | ⟨h, i, hi, uniq⟩)
    · exact ⟨0, h, Fin.cases (fun _ => rfl) (fun j hj => (clear j hj).elim)⟩
    · exact ⟨i.succ, hi, Fin.cases (fun z => (h z).elim)
        (fun j hj => Fin.succ_inj.mpr (uniq j hj))⟩

private theorem suffix (s : State) (a b : Mask m) :
    run s (List.ofFn a) (List.ofFn b) = .both ↔ Remaining s a b := by
  induction m generalizing s with
  | zero => cases s <;> simp [run, Remaining, Once, Missing]
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, run, ih]
    cases s <;> cases ha : a 0 <;> cases hb : b 0 <;>
      simp [advance, Remaining, missing_succ, once_succ, Loss, ha, hb] <;> rfl

private theorem once_exchange (a b : Mask m) :
    (Once (Loss a b) ∧ Once (Loss b a)) ↔ Exchange a b := by
  constructor
  · rintro ⟨⟨i, ⟨ai,bi⟩, li⟩, ⟨j, ⟨bj,aj⟩, gj⟩⟩
    refine ⟨i,j,ai,bi,aj,bj,?_⟩
    intro k ki kj
    cases ha : a k <;> cases hb : b k
    · rfl
    · exact (kj (gj k ⟨hb,ha⟩)).elim
    · exact (ki (li k ⟨ha,hb⟩)).elim
    · rfl
  · rintro ⟨i,j,ai,bi,aj,bj,rest⟩
    refine ⟨⟨i, ⟨ai,bi⟩, ?_⟩, ⟨j, ⟨bj,aj⟩, ?_⟩⟩
    · rintro k ⟨ka,kb⟩
      by_cases h : k = i
      · exact h
      have ne : k ≠ j := by rintro rfl; simp [ka] at aj
      have eq := rest k h ne
      simp [ka,kb] at eq
    · rintro k ⟨kb,ka⟩
      by_cases h : k = j
      · exact h
      have ne : k ≠ i := by rintro rfl; simp [ka] at ai
      have eq := rest k ne h
      simp [ka,kb] at eq

theorem cuts (a b : Mask m) : scan (List.ofFn a) (List.ofFn b) = true ↔ Exchange a b := by
  rw [scan, decide_eq_true_eq, suffix]
  exact once_exchange a b

theorem masks (a b : Mask m) : scan (hinges a) (hinges b) = true ↔ Exchange a b := by
  rw [scan, decide_eq_true_eq, hinges, hinges, suffix, ← once_exchange]
  have rev (u v : Mask m) :
      Loss (fun i => !(u i)) (fun i => !(v i)) = Loss v u := by
    funext i
    simp [Loss, and_comm]
  simp only [Remaining, rev, and_comm]

theorem raw (a b : Word) :
    scan a b = true ↔ a.length = b.length ∧
      Exchange (Binary.cuts a.length a) (Binary.cuts a.length b) := by
  constructor
  · intro ok
    have eq := same_width (of_decide_eq_true ok)
    refine ⟨eq, (masks _ _).mp ?_⟩
    rw [Binary.write rfl, Binary.write eq.symm]
    exact ok
  · rintro ⟨eq, h⟩
    have accept := (masks _ _).mpr h
    rw [Binary.write rfl, Binary.write eq.symm] at accept
    exact accept

theorem edge (r : Rule) (bits : Word) (a b : Mask (Wire.Width bits)) :
    (Wire.test r bits a && Wire.test r bits b && scan (hinges a) (hinges b)) =
      Masks.edge (Wire.test r bits) a b := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.and_eq_true, masks, Masks.edge_iff]
  exact and_assoc

def check (r : Rule) (bits a b : Word) : Bool :=
  Verifier.padded r bits a && Verifier.padded r bits b && scan a b

theorem on_words (r : Rule) (bits a b : Word)
    (ha : a.length = Wire.Width bits) (hb : b.length = Wire.Width bits) :
    check r bits a b =
      Masks.edge (Wire.test r bits) (Binary.cuts (Wire.Width bits) a)
        (Binary.cuts (Wire.Width bits) b) := by
  rw [← edge, Wire.test, Wire.test, Binary.write ha, Binary.write hb]
  rfl

open ConvexUnfolding

private theorem width {r : Rule} {bits a : Word} (h : Verifier.padded r bits a = true) :
    a.length = Wire.Width bits := by
  cases r with
  | weak =>
    obtain ⟨M,p,w,l,_,eq⟩ := (BinaryTarget.accepted_padded_unique bits a).mp h
    rw [eq]
    exact CountingBridge.padMask_length _ _ (by rw [l]; exact BinaryTarget.parseMesh_edge_bound _ _ p)
  | strict =>
    obtain ⟨M,p,w,l,_,eq⟩ := (SectionI.Strong.StrongTarget.accepted_padded_unique bits a).mp h
    rw [eq]
    exact CountingBridge.padMask_length _ _ (by rw [l]; exact BinaryTarget.parseMesh_edge_bound _ _ p)

theorem total (r : Rule) (bits a b : Word) :
    check r bits a b = true ↔
      a.length = Wire.Width bits ∧ b.length = Wire.Width bits ∧
      Masks.Step (Wire.test r bits) (Binary.cuts (Wire.Width bits) a)
        (Binary.cuts (Wire.Width bits) b) := by
  constructor
  · intro h
    have ok := h
    rw [check, Bool.and_eq_true, Bool.and_eq_true] at h
    have ha := width h.1.1
    have hb := width h.1.2
    rw [on_words r bits a b ha hb, Masks.edge_iff] at ok
    exact ⟨ha,hb,ok⟩
  · rintro ⟨ha,hb,ok⟩
    rw [on_words r bits a b ha hb, Masks.edge_iff]
    exact ok

theorem queries (r : Rule) :
    ∃ D : Machine, PolynomialTimeMachine D ∧ ∀ bits a b,
      (Accepts D (pairWords bits a) ∧ Accepts D (pairWords bits b) ∧ scan a b = true) ↔
      a.length = Wire.Width bits ∧ b.length = Wire.Width bits ∧
      Masks.Step (Wire.test r bits) (Binary.cuts (Wire.Width bits) a)
        (Binary.cuts (Wire.Width bits) b) := by
  obtain ⟨D, time, eq⟩ := Verifier.registered r
  refine ⟨D,time,?_⟩
  intro bits a b
  rw [eq,eq,← total,check,Bool.and_eq_true,Bool.and_eq_true]
  exact and_assoc.symm

end Bridge.ExchangeScan
