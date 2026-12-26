import SingleCut.Pairs
import SingleCut.Weights
import SingleCut.Slack

namespace SingleCut
open Marked

structure Problem (ι : Type) where
  variables : List ι
  cnf : CNF ι
  cover : ∀ i, i ∈ variables
  nd : variables.Nodup
  width : ∀ C ∈ cnf, C.length ≤ 5
  nonempty : ∀ C ∈ cnf, 0 < C.length

namespace Problem
variable {ι : Type} (d : Problem ι)

def labels := d.variables.flatMap Digits.labels
noncomputable def weight := Weights.weight d.variables d.cnf
def target := Digits.target d.variables d.cnf d.variables.length
noncomputable def W := (d.labels.map d.weight).sum
def Y := ((Slots.items d.cnf).map Slots.weight).sum
noncomputable def B := 101 * (1 + d.target + d.W + d.Y)
noncomputable def U := d.labels.length * d.B - d.W + d.target

theorem room : d.W + d.Y < d.B := by unfold B; omega

private theorem term_le {L : Type} (xs : List L) (f : L → Nat) (x : L) (hx : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · specialize ih h; omega

theorem label_mem : ∀ l, l ∈ d.labels := Weights.labels_cover _ d.cover
theorem label_nd : d.labels.Nodup := Weights.labels_nodup _ d.nd

noncomputable def hardware : Column.Hardware ι (Slots.Item d.cnf) where
  B := d.B
  U := d.U
  labels := d.labels
  items := Slots.items d.cnf
  discount := d.weight
  wt := Slots.weight
  cover := d.label_mem
  unique := d.label_nd
  allItems := Slots.allItems
  large := by
    intro l
    rw [Slots.total]
    exact Nat.le_of_lt (Weights.slack_lt_weight _ _ d.width l)
  small := by
    intro l
    have h : d.weight l ≤ d.W := term_le d.labels d.weight l (d.label_mem l)
    exact Nat.le_trans (Nat.add_le_add_right h d.Y) (Nat.le_of_lt d.room)

theorem budget : Column.Budget d.hardware d.target := by
  refine ⟨?_, d.room⟩
  change d.U + d.W = d.labels.length * d.B + d.target
  have le : d.W ≤ d.labels.length * d.B := by
    by_cases z : d.labels = []
    · simp [W,z]
    · have nz : 1 ≤ d.labels.length := List.length_pos_iff.mpr z
      have m := Nat.mul_le_mul_right d.B nz
      rw [Nat.one_mul] at m
      have := d.room
      omega
  unfold U
  omega

def switches (x : ι → Bool) : Column.Switches (Slots.Item d.cnf) :=
  Slots.prefixBits d.cnf (Digits.slackFor (fun l => x l.1 = l.2) d.cnf)

theorem paid {x : ι → Bool} (legal : models d.cnf x) :
    Column.base d.hardware (Column.choose x) + Column.extra d.hardware (d.switches x) = d.U := by
  apply d.budget.pay
  let P : Lit ι → Prop := fun l => x l.1 = l.2
  obtain ⟨hs, eq⟩ := Digits.encode P d.variables d.cnf d.variables.length x legal
    (fun _ _ => Iff.rfl)
  have total := Weights.decompose d.labels d.variables d.cnf P _ d.label_mem d.label_nd hs
  have count : Digits.count P d.labels = d.variables.length :=
    Weights.count_assignment d.variables x
  rw [count,eq] at total
  change mass d.labels d.weight P + Slots.selected (Slots.prefixBits d.cnf (Digits.slackFor P d.cnf)) = d.target
  rw [Slots.encode hs]
  have agree : mass d.labels d.weight P =
      (d.labels.map fun l => if P l then d.weight l else 0).sum := by
    unfold mass
    apply congrArg List.sum
    apply List.map_congr_left
    intro l _
    by_cases e : P l <;> simp [e]
  rw [agree]
  exact total

theorem fits {x : ι → Bool} (legal : models d.cnf x) :
    Column.Fits d.hardware (Column.choose x) (d.switches x) := by
  have p := d.paid legal
  unfold Column.Fits
  rw [p]
  exact ⟨Nat.le_refl _,Nat.le_add_right _ _⟩

theorem read {P Q : Lit ι → Prop} {j : Column.Switches (Slots.Item d.cnf)}
    (excl : ∀ l, ¬(P l ∧ Q l))
    (eq : Column.raw d.hardware P Q + Column.extra d.hardware j = d.U) :
    ∃ x, models d.cnf x ∧ ∀ i b, P (i,b) ↔ x i = b := by
  classical
  have t := d.budget.recover excl eq
  obtain ⟨ss, hs, hsl⟩ := Slots.decode d.nonempty j
  change mass d.labels d.weight P + Slots.selected j = d.target at t
  rw [hsl] at t
  have total := Weights.decompose d.labels d.variables d.cnf P ss d.label_mem d.label_nd hs
  apply Digits.decode d.variables d.cnf P ss (Digits.count P d.labels) d.variables.length
    d.cover d.width hs
  rw [← total]
  exact t

theorem lift {S : Type} {step : S → S → Prop}
    {place : Column.Seats ι → Column.Switches (Slots.Item d.cnf) → S}
    (r : Column.Realizes d.hardware step place) (sym : ∀ {s t}, step s t → step t s)
    {x y : ι → Bool} (path : Reach (Flip (models d.cnf)) x y) :
    Reach step (place (Column.choose x) (d.switches x)) (place (Column.choose y) (d.switches y)) :=
  Reach.lift (fun z => place (Column.choose z) (d.switches z))
    (fun f => r.flip sym (d.paid f.1) (d.paid f.2.1) f) path

end Problem
end SingleCut
