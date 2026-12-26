import VertexDecision.GridScan
import VertexDecision.LocalGrid

namespace VertexDecision.Trace

def samples (c : ℤ) (n : ℕ) : List ℤ :=
  (List.range (2*n)).map fun (i : ℕ) => c + (i : ℤ) - n

theorem samples_mem {c x : ℤ} {n : ℕ} (h : |x-c| < n) : x ∈ samples c n := by
  rw [abs_lt] at h
  unfold samples
  refine List.mem_map.mpr ⟨(x-c+n).toNat,List.mem_range.mpr ?_,?_⟩ <;> omega

def square (c : Pt) (n : ℕ) :=
  (samples c.1 n).flatMap fun i => (samples c.2 n).map fun j => (i,j)

theorem square_mem {c p : Pt} {n : ℕ} (h : near n p c) : p ∈ square c n :=
  List.mem_flatMap.mpr ⟨_,samples_mem h.1,List.mem_map.mpr ⟨_,samples_mem h.2,rfl⟩⟩

theorem square_length (c : Pt) (n : ℕ) : (square c n).length = 2*n*(2*n) := by
  unfold square
  have m : (samples c.1 n).length = 2*n := by simp [samples]
  conv => rhs; lhs; rw [← m]
  generalize samples c.1 n = l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul,ih]
    simp [samples,add_comm]

variable (L : ℕ) (A : Plans) (v : Node)

def cells (d : ℕ) : List ↥(carrier L A v) :=
  (square (anchor (v.origin 160)) d).filterMap fun p =>
    if h : cellTest L A v p then some ⟨p,(cellTest_iff _ _ _ _).mp h⟩ else none

theorem cells_size (d : ℕ) : (cells L A v d).length ≤ 2*d*(2*d) :=
  (List.length_filterMap_le _ _).trans_eq (square_length _ d)

theorem cells_mem {d : ℕ} (x : ↥(carrier L A v))
    (h : near d x.val (anchor (v.origin 160))) : x ∈ cells L A v d := by
  refine List.mem_filterMap.mpr ⟨_,square_mem h,?_⟩
  rw [dite_eq_left ((cellTest_iff _ _ _ _).mpr x.property)]

theorem around_length (u : Node) : (around u).length ≤ 9 := by
  cases u <;> simp [around]

end VertexDecision.Trace
