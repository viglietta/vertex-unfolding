import Bridge.TwoSafe

namespace Bridge.TwoRows
open Complexity SAT ThreeSAT SingleCut SourceFlip
set_option maxHeartbeats 700000

variable {n : Nat} {I F : CNF} {a b : Assignment}

def mix (a b : Assignment) (k : Nat) : Assignment := fun i => if i < k then b i else a i

theorem paint {k : Nat} (size : ∀ i, k ≤ i → a i = b i)
    (ok : ∀ t, Legal n I F (mix a b t)) :
    Reach (Step (system n I F)) a b := by
  have go (j : Nat) : Reach (Step (system n I F)) a (mix a b j) := by
    induction j with
    | zero => rw [show mix a b 0 = a by funext i; simp [mix]]; exact .refl _
    | succ j ih =>
      refine ih.trans (.single ⟨(valid ..).mpr (ok j),(valid ..).mpr (ok (j+1)),j,?_⟩)
      intro i ne
      simp only [mix,show i < j+1 ↔ i < j by omega]
  have eq : mix a b k = b := by
    funext i
    unfold mix
    split
    · rfl
    · exact size i (by omega)
  exact eq ▸ go k

def data (n : Nat) (x y : Assignment) (i : Nat) : Bool :=
  if i < n then x i else if i < 2*n then y (i-n) else
  if i < 3*n then x (i-2*n) else if i < 4*n then y (i-3*n) else false

def pack (n : Nat) (x y : Assignment) (m l r u d : Bool) : Assignment
  | 0 => m
  | 1 => l
  | 2 => r
  | 3 => u
  | 4 => d
  | i+5 => data n x y i

variable (n : Nat) (x y : Assignment) (m l r u d : Bool)

theorem packedX : AgreesBelow n (X (pack n x y m l r u d)) x := by
  intro i hi
  simp [X, Nat.add_comm 5,pack,data,hi]

theorem packedY : AgreesBelow n (Y n (pack n x y m l r u d)) y := by
  intro i hi
  simp only [Y,Nat.add_comm 5,pack,data]
  grind

theorem mirrorX (i : Nat) (hi : i < n) : pack n x y m l r u d (5+(2*n+i)) = x i := by
  simp only [Nat.add_comm 5,pack,data]
  grind

theorem mirrorY (i : Nat) (hi : i < n) : pack n x y m l r u d (5+(3*n+i)) = y i := by
  simp only [Nat.add_comm 5,pack,data]
  grind

theorem tail (i : Nat) (h : 5+4*n ≤ i) : pack n x y m l r u d i = false := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 5 ≤ i by omega)
  rw [hj, Nat.add_comm 5,pack,data]
  grind

theorem nearby {m' l' r' u' d' : Bool} (j : Nat)
    (eq : (j ≠ 0 → m = m') ∧ (j ≠ 1 → l = l') ∧ (j ≠ 2 → r = r') ∧
          (j ≠ 3 → u = u') ∧ (j ≠ 4 → d = d')) :
    Near (pack n x y m l r u d) (pack n x y m' l' r' u' d') := by
  refine ⟨j,?_⟩
  rintro (_|_|_|_|_|i) hi <;> simp only [pack] <;> grind

theorem mixed {a b : Assignment} {i : Nat} {v : Bool} (t : Nat)
    (ha : a i = v) (hb : b i = v) : mix a b t i = v := by simp [mix,ha,hb]

theorem empty_write :
    Reach (Step (system n I F)) zero (pack n x y false false false false false) := by
  apply paint (k := 5+4*n)
  · intro i hi
    exact (tail _ _ _ _ _ _ _ _ i hi).symm
  · intro t
    constructor <;> simp [mix,zero,pack]

theorem writeY (y' : Assignment) :
    Reach (Step (system n I F)) (pack n x y false true false true d)
      (pack n x y' false true false true d) := by
  apply paint (k := 5+4*n)
  · intro i hi
    rw [tail _ _ _ _ _ _ _ _ i hi,tail _ _ _ _ _ _ _ _ i hi]
  · intro t
    constructor
    · simp [mix,pack]
    · simp [mix,pack]
    · simp [mix,pack]
    · intro _ i hi
      exact (mixed (i:=5+i) t (packedX n x y false true false true d i hi) (packedX n x y' false true false true d i hi)).trans
        (mixed t (mirrorX n x y false true false true d i hi) (mirrorX n x y' false true false true d i hi)).symm
    all_goals simp [mix,pack]

theorem writeX (x' : Assignment) :
    Reach (Step (system n I F)) (pack n x y false false true true d)
      (pack n x' y false false true true d) := by
  apply paint (k := 5+4*n)
  · intro i hi
    rw [tail _ _ _ _ _ _ _ _ i hi,tail _ _ _ _ _ _ _ _ i hi]
  · intro t
    constructor
    · simp [mix,pack]
    · simp [mix,pack]
    · simp [mix,pack]
    · simp [mix,pack]
    · intro _ i hi
      exact (mixed (i:=5+(n+i)) t (packedY n x y false false true true d i hi) (packedY n x' y false false true true d i hi)).trans
        (mixed t (mirrorY n x y false false true true d i hi) (mirrorY n x' y false false true true d i hi)).symm
    all_goals simp [mix,pack]

end Bridge.TwoRows
