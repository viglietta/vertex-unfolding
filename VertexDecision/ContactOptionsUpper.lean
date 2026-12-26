import VertexDecision.ContactOptionsCorrect

namespace VertexDecision.ContactOptions.Printer
open Flare ETR
variable {A B F V : Type} {bits m n : ℕ}

def Cap (p : Formula A) (bits size : ℕ) := p.quadratic bits ∧ p.size ≤ size

def join (a b : ℕ) := a+b+1
def repeatCost (count size : ℕ) := (size+1)*count + 1

private theorem Cap.conj {p q : Formula A} (a : Cap p bits m) (b : Cap q bits n) :
    Cap (.and p q) bits (join m n) :=
  ⟨⟨a.1,b.1⟩,Nat.add_le_add_right (Nat.add_le_add a.2 b.2) 1⟩

private theorem Cap.disj {p q : Formula A} (a : Cap p bits m) (b : Cap q bits n) :
    Cap (.or p q) bits (join m n) :=
  ⟨⟨a.1,b.1⟩,Nat.add_le_add_right (Nat.add_le_add a.2 b.2) 1⟩

private theorem Cap.const (b : Bool) : Cap (.const b : Formula A) bits 1 := ⟨trivial,le_rfl⟩

private theorem Cap.all {xs : List B} {f : B → Formula A}
    (len : xs.length ≤ n) (p : ∀ x, Cap (f x) bits m) :
    Cap (allOf xs f) bits (repeatCost n m) :=
  ⟨quad_all fun x => (p x).1,(size_all xs f m fun x => (p x).2).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ len) 1)⟩

private theorem Cap.some {xs : List B} {f : B → Formula A}
    (len : xs.length ≤ n) (p : ∀ x, Cap (f x) bits m) :
    Cap (someOf xs f) bits (repeatCost n m) :=
  ⟨quad_some fun x => (p x).1,(size_some xs f m fun x => (p x).2).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ len) 1)⟩

def lineCost (m : ℕ) := join (repeatCost (m+1) 9) (repeatCost (m+1) 9)

private theorem cap_separate {s : Slot F V} {i j : F} {a b : List V}
    (la : a.length ≤ m+1) (lb : b.length ≤ m+1) :
    Cap (separate s i j a b) bits (lineCost m) := by
  refine Cap.conj (Cap.all la ?_) (Cap.all lb ?_)
  all_goals simp [Cap,project,cut,Formula.quadratic,Term.bounded,Term.degree,Formula.size,Term.size]

private theorem cap_yes (i j : F) : Cap (yes i j : Test F V) bits 3 := by
  simp [Cap,yes,flag,Formula.quadratic,Term.bounded,Term.degree,Formula.size,Term.size]

private theorem cap_no (i j : F) : Cap (no i j : Test F V) bits 3 := by
  simp [Cap,no,flag,Formula.quadratic,Term.bounded,Term.degree,Formula.size,Term.size]

private theorem cap_equal (i j : F) (v : V) : Cap (equal i j v) bits 7 := by
  simp [Cap,equal,Formula.quadratic,Term.bounded,Term.degree,Formula.size,Term.size]

def vertexCost (n m : ℕ) := repeatCost n (repeatCost m (join 1 (lineCost m)))

def pinsCost (n m : ℕ) :=
  let l := lineCost m
  repeatCost n (repeatCost n (join 1 (join l (repeatCost m (join 7 (join l l))))))

def arrowsCost (n m : ℕ) :=
  let a := repeatCost n (join 1 (repeatCost n 3))
  let b := repeatCost n (repeatCost n (join 3 (join 1 (join 3 (repeatCost m 7)))))
  let c := repeatCost n (repeatCost n (repeatCost n (join 3 (join 3 1))))
  let d := repeatCost n (repeatCost n (join 1 (join 3 (join 3 (lineCost m)))))
  join a (join b (join c d))

def contactCost (n m : ℕ) :=
  join (vertexCost n m) (join (join 1 (pinsCost n m)) (join 1 (repeatCost n (arrowsCost n m))))

def totalCost (n m : ℕ) := join (budget n m) (contactCost n m)

variable [DecidableEq F] [DecidableEq V] (fs : List F) (vs : F → List V)
  (arity : ∀ i, (vs i).length ≤ m)

include arity

omit [DecidableEq F] in
theorem cap_slot (s : Slot F V) :
    Cap (slot vs s) bits (lineCost m) := by
  have row (i : F) := (arity i).trans (Nat.le_succ m)
  have other (i : F) (v : V) : (others vs i v).length ≤ m+1 :=
    (List.length_filter_le _ _).trans (row i)
  rcases s with ⟨i,j⟩|⟨i,v⟩|⟨i,j,v⟩
  · exact cap_separate (row i) (row j)
  · exact cap_separate (other i v) (Nat.succ_le_succ (Nat.zero_le m))
  exact cap_separate (other i v) (row j)

omit [DecidableEq F] in
theorem cap_vertices : Cap (vertices fs vs) bits (vertexCost fs.length m) := by
  refine Cap.all le_rfl fun i => Cap.all (arity i) fun v => ?_
  exact (Cap.const _).conj (cap_slot vs arity _)

theorem cap_pins : Cap (pins fs vs) bits (pinsCost fs.length m) := by
  refine Cap.all le_rfl fun i => Cap.all le_rfl fun j => ?_
  have commonLen : (common vs i j).length ≤ m := (List.length_filter_le _ _).trans (arity i)
  exact (Cap.const _).disj ((cap_slot vs arity _).disj (Cap.some commonLen
    fun v => (cap_equal i j v).conj ((cap_slot vs arity _).conj (cap_slot vs arity _))))

theorem cap_arrows (root : F) : Cap (arrows fs vs root) bits (arrowsCost fs.length m) := by
  refine Cap.conj (Cap.all le_rfl ?_) (Cap.conj (Cap.all le_rfl ?_)
    (Cap.conj (Cap.all le_rfl ?_) (Cap.all le_rfl ?_)))
  · intro i
    exact (Cap.const _).disj (Cap.some le_rfl (cap_yes i))
  · intro i
    refine Cap.all le_rfl fun j => ?_
    have commonLen : (common vs i j).length ≤ m := (List.length_filter_le _ _).trans (arity i)
    refine (cap_no i j).disj ((Cap.const _).conj (Cap.conj ?_
      (Cap.some commonLen (cap_equal i j))))
    simp [Cap,height,Formula.quadratic,Term.bounded,Term.degree,Formula.size,Term.size]
  · intro i
    exact Cap.all le_rfl fun j => Cap.all le_rfl fun k =>
      (cap_no i j).disj ((cap_no i k).disj (Cap.const _))
  intro i
  exact Cap.all le_rfl fun j => (Cap.const _).disj
    ((cap_yes i j).disj ((cap_yes j i).disj (cap_slot vs arity _)))

theorem cap_extra (points tree : Bool) :
    Cap (extra fs vs points tree) bits (contactCost fs.length m) :=
  (cap_vertices fs vs arity).conj (((Cap.const _).disj (cap_pins fs vs arity)).conj
    ((Cap.const _).disj (Cap.some le_rfl (cap_arrows fs vs arity))))

theorem cap_build (pos : V → Point) (root : F) (points tree : Bool)
    {l : ℕ} (bound : CoordBound pos l) :
    Cap (build fs vs pos root points tree) (2*l+4) (totalCost fs.length m) := by
  refine Cap.conj ?_ (cap_extra fs vs arity points tree)
  have h := Formula.mapVars_preserve (Sum.inl : Names F V → Vars F V)
    (compile fs vs pos root) (2*l+4)
  exact ⟨h.2.mpr (quad_compile fs vs pos root bound),
    h.1.trans_le (size_compile fs vs pos root m arity)⟩

theorem upper [Fintype F] [Finite V] (pos : V → Point) (root : F)
    (points tree : Bool) {l : ℕ} (bound : CoordBound pos l)
    (full : ∀ i, i ∈ fs) (inj : Function.Injective (spatial ∘ pos)) :
    (build fs vs pos root points tree).size ≤ totalCost fs.length m ∧
    (build fs vs pos root points tree).quadratic (2*l+4) ∧
    ((∃ w, (build fs vs pos root points tree).eval w) ↔
      ContactOptions.Opens (spatial ∘ pos) (uses vs) points tree (fun _ => True)) := by
  have h := cap_build fs vs arity pos root points tree bound
  refine ⟨h.2,h.1,?_⟩
  simpa only [and_true] using correct fs vs full pos root inj points tree (fun _ => True)

end VertexDecision.ContactOptions.Printer
