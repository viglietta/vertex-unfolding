import SingleCut.Extras

namespace SingleCut.Masks

abbrev Mask (m : Nat) := Fin m → Bool

variable {m : Nat}

instance maskEq : DecidableEq (Mask m) := fun a b =>
  if h : ∀ i, a i = b i then .isTrue (funext h)
  else .isFalse (fun eq => h (congrFun eq))

def Step (valid : Mask m → Bool) (a b : Mask m) : Prop :=
  valid a = true ∧ valid b = true ∧
  ∃ i j, a i = true ∧ b i = false ∧ a j = false ∧ b j = true ∧
    ∀ k, k ≠ i → k ≠ j → a k = b k

instance (valid : Mask m → Bool) (a b : Mask m) : Decidable (Step valid a b) := by
  unfold Step
  infer_instance

def edge (valid : Mask m → Bool) (a b : Mask m) : Bool :=
  decide (Step valid a b)

variable {valid : Mask m → Bool} {a b : Mask m}

theorem edge_iff : edge valid a b = true ↔ Step valid a b := by
  unfold edge
  rw [decide_eq_true_eq]

theorem Step.symmetric (h : Step valid a b) : Step valid b a := by
  obtain ⟨va, vb, i, j, ai, bi, aj, bj, rest⟩ := h
  exact ⟨vb, va, j, i, bj, aj, bi, ai, fun k kj ki => (rest k ki kj).symm⟩

theorem Step.difference (h : Step valid a b) :
    ∃ i j, i ≠ j ∧ ∀ k, a k ≠ b k ↔ k = i ∨ k = j := by
  obtain ⟨_, _, i, j, ai, bi, aj, bj, rest⟩ := h
  have ne : i ≠ j := by
    intro eq
    rw [eq, aj] at ai
    contradiction
  refine ⟨i, j, ne, ?_⟩
  intro k
  constructor
  · intro diff
    by_cases ki : k = i
    · exact .inl ki
    · exact .inr (by
        by_cases kj : k = j
        · exact kj
        · exact (diff (rest k ki kj)).elim)
  · rintro (rfl | rfl)
    · simp [ai, bi]
    · simp [aj, bj]

theorem Step.deletion {V : Type} {u v : Fin m → V} {internal : Fin m → Prop}
    (h : Step valid a b) :
    Forest.AtMostOneLoss (Forest.cutAdj u v internal (fun i => a i = true))
      (Forest.cutAdj u v internal (fun i => b i = true)) := by
  obtain ⟨_, _, i, j, _, _, aj, _, rest⟩ := h
  apply Forest.loss_of_mask (e := i)
  intro k ak ki
  have kj : k ≠ j := by
    intro eq
    rw [eq, aj] at ak
    contradiction
  exact (rest k ki kj).symm.trans ak

def decode (m : Nat) (i : Nat) : Mask m := fun k => i.testBit k.val

def pack : (bits : Nat) → Mask bits → Nat
  | 0, _ => 0
  | n+1, a => 2 * pack n (fun j => a j.succ) + (a 0).toNat

theorem pack_bound (bits : Nat) (a : Mask bits) : pack bits a < 2^bits := by
  induction bits with
  | zero => simp [pack]
  | succ n ih =>
    have ht := ih (fun j => a j.succ)
    have hb := (a 0).toNat_le
    rw [pack,Nat.pow_succ]
    omega

theorem decode_pack (bits : Nat) (a : Mask bits) : decode bits (pack bits a) = a := by
  induction bits with
  | zero => funext j; exact Fin.elim0 j
  | succ n ih =>
    let t : Mask n := fun j => a j.succ
    have hb := (a 0).toNat_le
    funext j
    rw [pack]
    refine Fin.cases ?_ (fun k => ?_) j
    · change (2 * pack n t + (a 0).toNat).testBit 0 = a 0
      rw [Nat.testBit_zero]
      cases a 0 <;> simp <;> omega
    · change (2 * pack n t + (a 0).toNat).testBit k.val.succ = t k
      rw [Nat.testBit_succ, show (2 * pack n t + (a 0).toNat) / 2 = pack n t by omega]
      exact congrFun (ih t) k

theorem surjective (a : Mask m) : ∃ i < 2^m, decode m i = a :=
  ⟨pack m a, pack_bound m a, decode_pack m a⟩

end SingleCut.Masks
