import SingleCut.Walk

namespace SingleCut.Forest

variable {V : Type} {A B : V → V → Prop} {L R : V}

def AtMostOneLoss (A B : V → V → Prop) : Prop :=
  ∀ ⦃a b c d⦄, A a b → ¬ B a b → A c d → ¬ B c d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem missing {x y : V} (old : Reach A x y) (lost : ¬ Reach B x y) :
    ∃ a b, A a b ∧ ¬ B a b ∧ Reach A b y := by
  induction old with
  | refl => exact (lost (.refl _)).elim
  | @step a b c ab bc ih =>
    by_cases still : B a b
    · exact ih (fun tail => lost (.step still tail))
    · exact ⟨a, b, ab, still, bc⟩

theorem keepOneRoot (symA : ∀ {x y}, A x y → A y x)
    (sepA : ¬ Reach A L R) (one : AtMostOneLoss A B) :
    (∀ v, Reach A v L → Reach B v L) ∨ (∀ v, Reach A v R → Reach B v R) := by
  by_cases left : ∃ v, Reach A v L ∧ ¬ Reach B v L
  · right
    obtain ⟨v, start, lost⟩ := left
    obtain ⟨a, b, ab, abLost, bL⟩ := missing start lost
    intro w wR
    apply Classical.byContradiction
    intro wLost
    obtain ⟨c, d, cd, cdLost, dR⟩ := missing wR wLost
    apply sepA
    apply (bL.reverse symA).trans
    rcases one ab abLost cd cdLost with ⟨_, h⟩ | ⟨_, h⟩
    · exact h.symm ▸ dR
    · rw [h]
      exact .step cd dR
  · left
    intro v vL
    exact Classical.byContradiction (fun h => left ⟨v, vL, h⟩)

theorem comparableOn {active : V → Prop}
    (symA : ∀ {x y}, A x y → A y x) (symB : ∀ {x y}, B x y → B y x)
    (sepA : ¬ Reach A L R) (sepB : ¬ Reach B L R)
    (roots : ∀ v, active v → Reach A v L ∨ Reach A v R)
    (one : AtMostOneLoss A B) :
    (∀ v, active v → Reach A v L → Reach B v L) ∨
    (∀ v, active v → Reach B v L → Reach A v L) := by
  rcases keepOneRoot symA sepA one with keepL | keepR
  · exact .inl (fun v _ => keepL v)
  · right
    intro v av newL
    rcases roots v av with oldL | oldR
    · exact oldL
    · exact (sepB ((newL.reverse symB).trans (keepR v oldR))).elim

theorem comparable (symA : ∀ {x y}, A x y → A y x) (symB : ∀ {x y}, B x y → B y x)
    (sepA : ¬ Reach A L R) (sepB : ¬ Reach B L R)
    (roots : ∀ v, Reach A v L ∨ Reach A v R) (one : AtMostOneLoss A B) :
    (∀ v, Reach A v L → Reach B v L) ∨ (∀ v, Reach B v L → Reach A v L) := by
  rcases comparableOn (active := fun _ => True) symA symB sepA sepB (fun v _ => roots v) one
    with h | h
  · exact .inl (fun v => h v trivial)
  · exact .inr (fun v => h v trivial)

end SingleCut.Forest
