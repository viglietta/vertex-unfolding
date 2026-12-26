import SingleCut.Space
import SingleCut.Masks

namespace SingleCut.Decision
open Masks

variable {m : Nat}

def decidePath (valid : Mask m → Bool) (a b : Mask m) : Bool :=
  if valid a && valid b then Space.path (edge valid) (decode m) m a b else false

theorem decidePath_iff (valid : Mask m → Bool) (a b : Mask m) :
    decidePath valid a b = true ↔
    valid a = true ∧ valid b = true ∧ Reach (Masks.Step valid) a b := by
  have h : (fun x y => edge valid x y = true) = Masks.Step valid :=
    funext fun _ => funext fun _ => propext edge_iff
  unfold decidePath
  split
  next hv =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hv
    rw [Space.path_iff _ _ _ Masks.surjective, h]
    simp [ha,hb]
  next hv =>
    rw [Bool.and_eq_true] at hv
    simp only [Bool.false_eq_true, false_iff]
    exact fun p => hv ⟨p.1,p.2.1⟩

def start (valid : Mask m → Bool) (a b : Mask m) : Space.State (Mask m) :=
  if valid a && valid b then (.run m a b, []) else (.done false, [])

def transition (valid : Mask m → Bool) : Space.State (Mask m) → Space.State (Mask m) → Prop :=
  Space.Step (edge valid) (decode m) m

theorem returns (valid : Mask m → Bool) (a b : Mask m) :
    Reach (transition valid) (start valid a b) (.done (decidePath valid a b), []) := by
  unfold start decidePath
  split
  · exact Space.runs _ _ _ _ _ _ _
  · exact .refl _

theorem start_good (valid : Mask m → Bool) (a b : Mask m) :
    Space.Good m (start valid a b) := by
  unfold start
  split
  · exact Space.Fits.empty
  · exact ⟨m,Space.Fits.empty⟩

theorem machine (valid : Mask m → Bool) (a b : Mask m) :
    let T := transition valid
    let s₀ := start valid a b
    (∃ ans, Reach T s₀ (.done ans, []) ∧ (ans = true ↔
      valid a = true ∧ valid b = true ∧ Reach (Masks.Step valid) a b)) ∧
    (∀ s, Reach T s₀ s →
      Space.readCode (decode m) (Space.code (pack m) s) = s ∧
      (Space.code (pack m) s).length * (m+2) ≤ 5 * (m+1) * (m+2) ∧
      ∀ n ∈ Space.code (pack m) s, n < 2^(m+2)) := by
  refine ⟨⟨_, returns valid a b, decidePath_iff valid a b⟩, ?_⟩
  intro s p
  obtain ⟨hlen,hw⟩ := Space.code_bounds (pack_bound m)
    (Space.good_of_reach p (start_good valid a b))
  exact ⟨Space.read_code (decode_pack m) s, Nat.mul_le_mul_right _ hlen, hw⟩

end SingleCut.Decision
