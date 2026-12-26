import SingleCut.Walk

namespace SingleCut.Marked

variable {ι : Type}

def pack (x : ι → Bool) (a b : Bool) : Sum ι Bool → Bool
  | .inl i => x i
  | .inr false => a
  | .inr true => b

def data (u : Sum ι Bool → Bool) : ι → Bool := fun i => u (.inl i)

def extended (legal mark : (ι → Bool) → Prop) (u : Sum ι Bool → Bool) : Prop :=
  legal (data u) ∧
    (u (.inr false) = false ∨ u (.inr true) = true) ∧
    (u (.inr false) = true ∨ u (.inr true) = false ∨ mark (data u))

variable {legal mark : (ι → Bool) → Prop} {x y : ι → Bool}
  {u v : Sum ι Bool → Bool}

@[simp] theorem data_pack (x : ι → Bool) (a b : Bool) :
    data (pack x a b) = x := rfl

@[simp] theorem resting (x : ι → Bool) (t : Bool) :
    extended legal mark (pack x t t) ↔ legal x := by
  cases t <;> simp [extended, pack]

@[simp] theorem passage (x : ι → Bool) :
    extended legal mark (pack x false true) ↔ legal x ∧ mark x := by
  simp [extended, pack]

theorem project (e : Flip (extended legal mark) u v) :
    Reach (Flip legal) (data u) (data v) := by
  obtain ⟨hu, hv, i, hi, hrest⟩ := e
  cases i with
  | inl i =>
    exact .single ⟨hu.1, hv.1, i, hi,
      fun j h => hrest (.inl j) (by simpa using h)⟩
  | inr b =>
    have h : data u = data v := funext fun j => hrest (.inl j) (by simp)
    rw [h]
    exact .refl _

theorem switch_forces_mark (e : Flip (extended legal mark) u v)
    (hu : u (.inr true) = false) (hv : v (.inr true) = true) :
    mark (data v) := by
  obtain ⟨old, new, i, _, hrest⟩ := e
  have hi : Sum.inr true = i := by
    cases i with
    | inl i => have h := hrest (.inr true) (by simp); simp [hu, hv] at h
    | inr i =>
      cases i with
      | true => rfl
      | false => have h := hrest (.inr true) (by simp); simp [hu, hv] at h
  subst i
  have oldA : u (.inr false) = false := by
    simpa [hu] using old.2.1
  have newA : v (.inr false) = false :=
    (hrest (.inr false) (by simp)).symm.trans oldA
  simpa [hv, newA] using new.2.2

theorem first_switch (p : Reach (Flip (extended legal mark)) u v)
    (hu : u (.inr true) = false) (hv : v (.inr true) = true) :
    ∃ z, Reach (Flip legal) (data u) z ∧ mark z := by
  induction p with
  | refl => simp [hu] at hv
  | @step a b c e _ ih =>
    cases hb : b (.inr true) with
    | false =>
      obtain ⟨z, path, hz⟩ := ih hb hv
      exact ⟨z, (project e).trans path, hz⟩
    | true => exact ⟨data b, project e, switch_forces_mark e hu hb⟩

private theorem backwards (e : Flip legal x y) : Flip legal y x := by
  obtain ⟨hx, hy, i, hi, h⟩ := e
  exact ⟨hy, hx, i, Ne.symm hi, fun j hj => (h j hj).symm⟩

theorem lift_rest (t : Bool) (p : Reach (Flip legal) x y) :
    Reach (Flip (extended legal mark)) (pack x t t) (pack y t t) := by
  refine Reach.lift (fun z => pack z t t) ?_ p
  rintro a b ⟨ha, hb, i, hi, h⟩
  refine .single ⟨(resting a t).2 ha, (resting b t).2 hb, .inl i, hi, ?_⟩
  intro j hj
  cases j with
  | inl j => exact h j (by simpa using hj)
  | inr j => cases j <;> rfl

theorem turn (hx : legal x) (hm : mark x) :
    Reach (Flip (extended legal mark)) (pack x false false) (pack x true true) := by
  have pass : extended legal mark (pack x false true) := (passage _).2 ⟨hx, hm⟩
  refine Reach.step ⟨(resting _ _).2 hx, pass, .inr true, by simp [pack], ?_⟩
    (.single ⟨pass, (resting _ _).2 hx, .inr false, by simp [pack], ?_⟩)
  all_goals
    intro i hi
    cases i with
    | inl i => rfl
    | inr i => cases i <;> first | rfl | exact (hi rfl).elim

theorem reach_iff (legal mark : (ι → Bool) → Prop) (x : ι → Bool) (hx : legal x) :
    Reach (Flip (extended legal mark)) (pack x false false) (pack x true true) ↔
    ∃ y, Reach (Flip legal) x y ∧ mark y := by
  constructor
  · intro p
    exact first_switch p rfl rfl
  · rintro ⟨y, p, hm⟩
    have hy : legal y := by
      induction p with
      | refl => exact hx
      | step e _ ih => exact ih e.2.1 hm
    exact (lift_rest false p).trans ((turn hy hm).trans (lift_rest true (p.reverse backwards)))

abbrev Lit (ι : Type) := ι × Bool
abbrev Clause (ι : Type) := List (Lit ι)
abbrev CNF (ι : Type) := List (Clause ι)

def models (F : CNF ι) (x : ι → Bool) : Prop :=
  ∀ C ∈ F, ∃ l ∈ C, x l.1 = l.2

def oldLiteral (l : Lit ι) : Lit (Sum ι Bool) := (.inl l.1, l.2)

def gate (F : CNF ι) (m : Lit ι) : CNF (Sum ι Bool) :=
  [(.inr false, false), (.inr true, true)] ::
  [(.inr false, true), (.inr true, false), oldLiteral m] ::
  F.map (List.map oldLiteral)

@[simp] theorem models_cons (C : Clause ι) (F : CNF ι) (x : ι → Bool) :
    models (C :: F) x ↔ (∃ l ∈ C, x l.1 = l.2) ∧ models F x := by
  simp [models]

@[simp] theorem models_rename (F : CNF ι) (u : Sum ι Bool → Bool) :
    models (F.map (List.map oldLiteral)) u ↔ models F (data u) := by
  constructor
  · intro h C hC
    obtain ⟨j, hj, hv⟩ := h (C.map oldLiteral) (List.mem_map.mpr ⟨C, hC, rfl⟩)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hj
    exact ⟨l, hl, hv⟩
  · intro h C hC
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
    obtain ⟨l, hl, hv⟩ := h D hD
    exact ⟨oldLiteral l, List.mem_map.mpr ⟨l, hl, rfl⟩, hv⟩

theorem models_gate (F : CNF ι) (m : Lit ι) :
    models (gate F m) = extended (models F) (fun z => z m.1 = m.2) := by
  funext u
  apply propext
  simp [gate, extended, oldLiteral, data]
  exact ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩

theorem gate_iff (F : CNF ι) (m : Lit ι) (x : ι → Bool) (hx : models F x) :
    Reach (Flip (models (gate F m))) (pack x false false) (pack x true true) ↔
    ∃ y, Reach (Flip (models F)) x y ∧ y m.1 = m.2 := by
  rw [models_gate]
  exact reach_iff _ _ _ hx

inductive Node (ι : Type) where
  | orNode (a b c : Lit ι)
  | andNode (a b c : Lit ι)

def incoming (x : ι → Bool) (l : Lit ι) : Nat := if x l.1 = l.2 then 1 else 0

def inflow (x : ι → Bool) : Node ι → Nat
  | .orNode a b c => 2 * incoming x a + 2 * incoming x b + 2 * incoming x c
  | .andNode a b c => 2 * incoming x a + incoming x b + incoming x c

def valid (G : List (Node ι)) (x : ι → Bool) : Prop :=
  ∀ v ∈ G, 2 ≤ inflow x v

def clauses : Node ι → CNF ι
  | .orNode a b c => [[a, b, c]]
  | .andNode a b c => [[a, b], [a, c]]

def formula (G : List (Node ι)) : CNF ι := G.flatMap clauses

theorem node_iff (v : Node ι) (x : ι → Bool) :
    models (clauses v) x ↔ 2 ≤ inflow x v := by
  cases v with
  | orNode a b c | andNode a b c =>
    obtain ⟨a, i⟩ := a
    obtain ⟨b, j⟩ := b
    obtain ⟨c, k⟩ := c
    by_cases ha : x a = i <;>
      by_cases hb : x b = j <;>
      by_cases hc : x c = k <;>
      simp [clauses, models, inflow, incoming, exists_or, ha, hb, hc]

theorem models_formula (G : List (Node ι)) : models (formula G) = valid G := by
  funext x
  apply propext
  constructor
  · intro h v hv
    apply (node_iff v x).mp
    exact fun C hC => h C (List.mem_flatMap.mpr ⟨v, hv, hC⟩)
  · intro h C hC
    obtain ⟨v, hv, hc⟩ := List.mem_flatMap.mp hC
    exact (node_iff v x).mpr (h v hv) C hc

theorem ncl_iff (G : List (Node ι)) (e : ι) (x : ι → Bool) (hx : valid G x) :
    Reach (Flip (models (gate (formula G) (e, !(x e)))))
      (pack x false false) (pack x true true) ↔
    ∃ y, Reach (Flip (valid G)) x y ∧ y e ≠ x e := by
  have h := gate_iff (formula G) (e, !(x e)) x (by rw [models_formula]; exact hx)
  rw [models_formula] at h
  refine h.trans ?_
  apply exists_congr
  intro y
  cases x e <;> cases y e <;> simp

theorem endpoints (G : List (Node ι)) (e : ι) (x : ι → Bool) (hx : valid G x) :
    let F := gate (formula G) (e, !(x e))
    models F (pack x false false) ∧ models F (pack x true true) ∧
      ¬ models F (pack x true false) ∧ ¬ models F (pack x false true) := by
  dsimp only
  rw [models_gate, models_formula]
  cases he : x e <;> simp [extended, pack, hx, he]

theorem differs_iff (x : ι → Bool) (i : Sum ι Bool) :
    pack x false false i ≠ pack x true true i ↔
      i = .inr false ∨ i = .inr true := by
  cases i with
  | inl j => simp [pack]
  | inr b => cases b <;> simp [pack]

theorem clause_bound (G : List (Node ι)) (m : Lit ι) :
    (gate (formula G) m).length ≤ 2 * G.length + 2 := by
  have bound : (formula G).length ≤ 2 * G.length := by
    induction G with
    | nil => simp [formula]
    | cons v G ih =>
      have h : (clauses v).length ≤ 2 := by cases v <;> simp [clauses]
      simp only [formula, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  simp only [gate, List.length_cons, List.length_map]
  omega

theorem width_bound (G : List (Node ι)) (m : Lit ι) :
    ∀ C ∈ gate (formula G) m, C.length ≤ 3 := by
  intro C hC
  simp only [gate, List.mem_cons, List.mem_map] at hC
  rcases hC with rfl | rfl | ⟨D, hD, rfl⟩
  · simp
  · simp
  · rw [List.length_map]
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hD
    cases v <;> simp [clauses] at hv
    · subst D
      simp
    · rcases hv with rfl | rfl <;> simp

end SingleCut.Marked
