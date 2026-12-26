import VertexDecision.UniversalMeasureClear

noncomputable section
namespace VertexDecision.Universal.Measure
open Flare Ten.End UniversalWrite
open Lock.Plate (hand)
open PhysicalHinge (Direct turn turn_view turn_direct shift shift_view shift_direct)
open Ten.World (Pose)
open Branches (Turn)
open Supply.Bank (input)
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option Elab.async false

variable {d δ t : ℝ} {u : ℤ} {x y o v w : V2} {up b : Bool}

variable {q : Pull}

inductive Part
  | bar
  | top
  | face (up b : Bool)
  deriving DecidableEq, Fintype

def flat (d δ : ℝ) (v : V2) (q : Pull) : Part → Set V2
  | .bar => stick v
  | .top => addAt v (pendantAt d δ)
  | .face up b => addAt (jawAt v q up b) (Jaw.vertices d δ up b)

def Pair (i j a b : Part) := (i = a ∧ j = b) ∨ (i = b ∧ j = a)

def Meets (v : V2) (i j : Part) (x : V2) :=
  (Pair i j .bar (.face false true) ∧ x = 0) ∨ (Pair i j .bar .top ∧ x = v)

theorem jaws (a : Station d δ v q) (up b high right : Bool)
    (ne : Part.face up b ≠ Part.face high right) :
    Disjoint (jaw d δ v q up b) (jaw d δ v q high right) := by
  cases up <;> cases high
  · cases b <;> cases right <;> first | contradiction | exact a.lower | exact a.lower.symm
  · exact a.cross _ _
  · exact (a.cross _ _).symm
  cases b <;> cases right <;> first | contradiction | exact a.upper | exact a.upper.symm

theorem top_jaw (a : Station d δ v q) (up b : Bool) :
    Disjoint (cap d δ v) (jaw d δ v q up b) := by
  cases up
  · exact (a.away _).symm
  exact a.head _

theorem contacts (a : Station d δ v q) (i j : Part) (ne : i ≠ j) (x : V2) :
    x ∈ convexHull ℝ (flat d δ v q i) ∩ convexHull ℝ (flat d δ v q j) ↔ Meets v i j x := by
  have none {A B : Set V2} (k : Disjoint A B) : x ∈ A ∩ B ↔ False := by
    rw [Set.disjoint_iff_inter_eq_empty.mp k]
    exact iff_false_intro (Set.notMem_empty _)
  cases i <;> cases j
  · contradiction
  · change x ∈ convexHull ℝ (stick v) ∩ cap d δ v ↔ _
    simp [a.tip,Meets,Pair]
  · rename_i up b
    change x ∈ convexHull ℝ (stick v) ∩ jaw d δ v q up b ↔ _
    cases up
    · cases b
      · simp [none a.right,Meets,Pair]
      simp [a.pin,Meets,Pair]
    simp [none (a.bar b),Meets,Pair]
  · rw [Set.inter_comm]
    change x ∈ convexHull ℝ (stick v) ∩ cap d δ v ↔ _
    simp [a.tip,Meets,Pair]
  · contradiction
  · rename_i up b
    change x ∈ cap d δ v ∩ jaw d δ v q up b ↔ _
    rw [none (top_jaw a up b)]
    simp [Meets,Pair]
  · rename_i up b
    rw [Set.inter_comm]
    change x ∈ convexHull ℝ (stick v) ∩ jaw d δ v q up b ↔ _
    cases up
    · cases b
      · simp [none a.right,Meets,Pair]
      simp [a.pin,Meets,Pair]
    simp [none (a.bar b),Meets,Pair]
  · rename_i up b
    change x ∈ jaw d δ v q up b ∩ cap d δ v ↔ _
    rw [none (top_jaw a up b).symm]
    simp [Meets,Pair]
  rename_i up b high right
  change x ∈ jaw d δ v q up b ∩ jaw d δ v q high right ↔ _
  rw [none (jaws a up b high right ne)]
  simp [Meets,Pair]

end VertexDecision.Universal.Measure
