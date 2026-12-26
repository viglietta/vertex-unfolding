import VertexDecision.DistanceGap

noncomputable section
namespace VertexDecision.RealSystem.Distance

variable {V W : Type} {k : ℕ}

abbrev Extra (V : Type) (k : ℕ) := (V × Fin 4) ⊕ Fin (k+1)

def old (i : V) : Extra V k := .inl (i,0)
def slack (i : V) : Extra V k := .inl (i,1)
def pot (j : Fin (k+1)) : Extra V k := .inr j

def boxGates (i : V) (k : ℕ) : List (Gate (Extra V k)) :=
  [.mul (old i) (old i) (.inl (i,2)), .mul (slack i) (slack i) (.inl (i,3)),
   .add (.inl (i,2)) (.inl (i,3)) (pot (Fin.last k))]

def shield (vs : List V) (k : ℕ) : List (Gate (Extra V k)) :=
  .one (pot 0) :: (List.ofFn fun i : Fin k =>
    Gate.add (pot i.castSucc) (pot i.castSucc) (pot i.succ)) ++
    vs.flatMap (fun i => boxGates i k)

def enclosing (vs : List V) (G : List (Gate V)) (k : ℕ) : List (Gate (Extra V k)) :=
  G.map (Gate.rename old) ++ shield vs k

theorem size_enclosing (vs : List V) (G : List (Gate V)) (k : ℕ) :
    (enclosing vs G k).length = G.length + (1+k+3*vs.length) := by
  have h : (vs.flatMap (fun i => boxGates i k)).length = 3*vs.length := by
    induction vs with
    | nil => simp
    | cons i vs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 3 + _ = _
      omega
  simp only [enclosing,shield,List.length_append,List.length_cons,List.length_ofFn,
    List.length_map,h]
  omega

def extend (x : V → ℝ) (k : ℕ) : Extra V k → ℝ
  | .inl (i,0) => x i
  | .inl (i,1) => Real.sqrt (2^k-(x i)^2)
  | .inl (i,2) => (x i)^2
  | .inl (i,3) => 2^k-(x i)^2
  | .inr j => 2^j.val

theorem shield_ok {x : V → ℝ} (bound : ∀ i, (x i)^2 ≤ 2^k) (vs : List V) :
    Solves (shield vs k) (extend x k) := by
  intro g hg
  simp only [shield,List.mem_cons,List.mem_append,List.mem_ofFn,List.mem_flatMap,
    boxGates,List.not_mem_nil,or_false] at hg
  rcases hg with (rfl|⟨j,rfl⟩)|⟨i,_,rfl|rfl|rfl⟩
  · norm_num [Gate.holds,extend,pot]
  · simp [Gate.holds,extend,pot,pow_succ]; ring
  · simp [Gate.holds,extend,old,sq]
  · simp [Gate.holds,extend,slack,← sq,Real.sq_sqrt (sub_nonneg.mpr (bound i))]
  · simp [Gate.holds,extend,pot]

theorem split_error (G H : List (Gate V)) (x : V → ℝ) :
    sumSquares (G++H) x = sumSquares G x + sumSquares H x := by
  simp [sumSquares]

theorem rename_error (G : List (Gate V)) (f : V → W) (x : W → ℝ) :
    sumSquares (G.map (Gate.rename f)) x = sumSquares G (x ∘ f) := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    change (residual (g.rename f) x)^2 + _ = (residual g (x ∘ f))^2 + _
    rw [show residual (g.rename f) x = residual g (x ∘ f) by cases g <;> rfl]
    exact congrArg (_ + ·) ih

theorem exact_error {x : V → ℝ} (bound : ∀ i, (x i)^2 ≤ 2^k) (vs : List V)
    (G : List (Gate V)) :
    sumSquares (enclosing vs G k) (extend x k) = sumSquares G x := by
  rw [enclosing,split_error,rename_error,squares_zero.mpr (shield_ok bound vs),add_zero]
  rfl

theorem residual_small {G : List (Gate V)} {w : V → ℝ}
    (h : sumSquares G w ≤ 1) {g : Gate V} (e : g ∈ G) : |residual g w| ≤ 1 := by
  have u : (residual g w)^2 ≤ sumSquares G w := by
    induction G with
    | nil => simp at e
    | cons i G ih =>
      change _ ≤ (residual i w)^2 + sumSquares G w
      rcases List.mem_cons.mp e with rfl|ee
      · exact le_add_of_nonneg_right (squares_nonneg _ _)
      · exact le_add_of_nonneg_of_le (sq_nonneg _) (ih (by
          exact (le_add_of_nonneg_left (sq_nonneg (residual i w))).trans h) ee)
  exact abs_le.mpr ⟨by nlinarith only [u,h],by nlinarith only [u,h]⟩

end VertexDecision.RealSystem.Distance
