import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic

namespace Flare
open Relation

variable {Core : Type*} {Disk : Type*} {Piece : Type*} {F : Type*}

theorem disk_path (R : Core → Disk → Prop) (label : F → Core ⊕ Disk) (adj : F → F → Prop)
    (compat : ∀ x y, adj x y → label x = label y ∨
      (∃ c d, label x = .inl c ∧ label y = .inr d ∧ R c d) ∨
      (∃ c d, label x = .inr d ∧ label y = .inl c ∧ R c d))
    {x y : F} {a b : Disk} (hx : label x = .inr a) (hy : label y = .inr b)
    (path : ReflTransGen adj x y) :
    ReflTransGen (fun i j => ∃ c, R c i ∧ R c j) a b := by
  let connected := ReflTransGen (fun i j => ∃ c, R c i ∧ R c j) a
  let visit : Core ⊕ Disk → Prop
    | .inl c => ∃ i, connected i ∧ R c i
    | .inr d => connected d
  have ends : visit (label y) := by
    clear hy
    induction path with
    | refl => rw [hx]
    | @tail u v _ e ih =>
      rcases compat u v e with eq | ⟨c, d, cu, dv, cd⟩ | ⟨c, d, du, cv, cd⟩
      · rw [← eq]
        exact ih
      · rw [cu] at ih
        rw [dv]
        obtain ⟨i, p, ci⟩ := ih
        exact ReflTransGen.tail p ⟨c, ci, cd⟩
      · rw [du] at ih
        rw [cv]
        exact ⟨d, ih, cd⟩
  rw [hy] at ends
  exact ends

private def Jump (R : Core → Disk → Prop) (nodes : Finset Core) (x y : Disk) : Prop :=
  ∃ c ∈ nodes, R c x ∧ R c y

private def Covered (R : Core → Disk → Prop) (nodes : Finset Core) (seeds : Finset Disk)
    (x : Disk) : Prop :=
  ∃ z ∈ seeds, ReflTransGen (Jump R nodes) z x

private theorem propagate {R : Core → Disk → Prop} {nodes : Finset Core}
    {seeds : Finset Disk} (cover : ∀ x, Covered R nodes seeds x) (P : Disk → Prop)
    (start : ∀ x ∈ seeds, P x)
    (step : ∀ x y, P x → Jump R nodes x y → P y) : ∀ x, P x := by
  intro x
  obtain ⟨z, hz, path⟩ := cover x
  induction path with
  | refl => exact start _ hz
  | tail _ e ih => exact step _ _ ih e

private theorem seed_count [Fintype Disk] (R : Core → Disk → Prop)
    (few : ∀ c a b d, R c a → R c b → R c d → a = b ∨ a = d ∨ b = d)
    (nodes : Finset Core) (seeds : Finset Disk) (cover : ∀ x, Covered R nodes seeds x) :
    Fintype.card Disk ≤ nodes.card + seeds.card := by
  classical
  induction nodes using Finset.induction_on generalizing seeds with
  | empty =>
    have sub : (Finset.univ : Finset Disk) ⊆ seeds := by
      intro x _
      exact propagate cover (· ∈ seeds) (fun _ h => h)
        (fun _ _ _ ⟨_, h, _⟩ => (Finset.notMem_empty _ h).elim) x
    simpa using Finset.card_le_card sub
  | @insert c nodes fresh ih =>
    rw [Finset.card_insert_of_notMem fresh]
    by_cases split : ∃ a b, R c a ∧ R c b ∧ Covered R nodes seeds a ∧ ¬Covered R nodes seeds b
    · obtain ⟨a, b, ha, hb, pa, nb⟩ := split
      have diff : a ≠ b := fun e => nb (e ▸ pa)
      have extend : ∀ d, Covered R nodes (insert b seeds) d := by
        apply propagate cover
        · exact fun x hx => ⟨x, Finset.mem_insert_of_mem hx, .refl⟩
        · rintro x y ⟨z, hz, p⟩ ⟨i, hi, ix, iy⟩
          rcases Finset.mem_insert.mp hi with rfl | old
          · rcases few _ a b y ha hb iy with bad | rfl | rfl
            · exact (diff bad).elim
            · obtain ⟨w, hw, q⟩ := pa
              exact ⟨w, Finset.mem_insert_of_mem hw, q⟩
            · exact ⟨_, Finset.mem_insert_self _ _, .refl⟩
          · exact ⟨z, hz, p.tail ⟨i, old, ix, iy⟩⟩
      have h := ih _ extend
      have bound := Finset.card_insert_le b seeds
      omega
    · have keep : ∀ d, Covered R nodes seeds d := by
        apply propagate cover
        · exact fun x hx => ⟨x, hx, .refl⟩
        · rintro x y px ⟨i, hi, ix, iy⟩
          rcases Finset.mem_insert.mp hi with rfl | old
          · exact Classical.byContradiction (fun ny => split ⟨x, y, ix, iy, px, ny⟩)
          · obtain ⟨z, hz, p⟩ := px
            exact ⟨z, hz, p.tail ⟨i, old, ix, iy⟩⟩
      have h := ih _ keep
      omega

theorem disk_count [Fintype Core] [Fintype Disk] [Fintype Piece]
    (R : Core → Disk → Prop)
    (few : ∀ c a b d, R c a → R c b → R c d → a = b ∨ a = d ∨ b = d)
    (piece : Disk → Piece)
    (linked : ∀ a b, piece a = piece b → ReflTransGen (fun i j => ∃ c, R c i ∧ R c j) a b) :
    Fintype.card Disk ≤ Fintype.card Core + Fintype.card Piece := by
  classical
  cases isEmpty_or_nonempty Disk with
  | inl h => simp
  | inr h =>
    let pick := Function.invFun piece
    have cover : ∀ d, Covered R Finset.univ (Finset.univ.image pick) d := by
      intro d
      refine ⟨pick (piece d), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      have same : piece (pick (piece d)) = piece d := Function.invFun_eq ⟨d, rfl⟩
      have widen : (fun i j => ∃ c, R c i ∧ R c j) ≤ Jump R Finset.univ := by
        rintro _ _ ⟨c, a, b⟩
        exact ⟨c, Finset.mem_univ _, a, b⟩
      exact ReflTransGen.mono widen _ _ (linked _ _ same)
    exact (seed_count R few _ _ cover).trans (Nat.add_le_add_left Finset.card_image_le _)

end Flare
