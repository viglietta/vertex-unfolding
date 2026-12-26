import VertexDecision.UniversalSweepChain
import VertexDecision.UniversalDecorKit

noncomputable section
namespace VertexDecision.Universal.Travel
open Flare Tilt Cap Relation
open Lock.Plate (Perimeter)
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option Elab.async false

def First (xs : List V2) (f : V2 → P2) (q : V2) :=
  ∀ x ∈ Lock.Plate.corners xs, x ≠ q → (real2 (f q)).1 < (real2 (f x)).1

variable {U K : Type}

def Entry (G : Links U K) (xs : U → List V2) (j : K ⊕ K → V2)
    (f : U → V2 → P2) (u v : U) : Prop :=
  ∃ k, (G.left k = u ∧ G.right k = v ∧ First (xs v) (f v) (j (.inr k))) ∨
       (G.right k = u ∧ G.left k = v ∧ First (xs v) (f v) (j (.inl k)))

variable (A : Kit U K) (f : U → V2 → P2) [Fintype U] [Fintype K] [Nonempty U]

theorem move {u v : U} (a : Entry A.graph A.list A.joint f u v) :
    ∃ t q : A.Flag, A.pins.owner t = v ∧ A.pins.owner q = u ∧
      A.pins.point t = A.pins.point q ∧ First (A.list v) (f v) t.2.val := by
  rcases a with ⟨k,⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩⟩
  · exact ⟨A.pin (.inr k),A.pin (.inl k),rfl,rfl,(A.pins.joint k).symm,h⟩
  exact ⟨A.pin (.inl k),A.pin (.inr k),rfl,rfl,A.pins.joint k,h⟩

theorem ancestry (root : U)
    (paths : ∀ y, ReflTransGen (Entry A.graph A.list A.joint f) root y) :
    ∃ P : A.pins.Ancestry, P.root = root ∧ A.Ahead P f := by
  let J := Entry A.graph A.list A.joint f
  have reach (y : U) : ∃ n, Steps J root y n := by
    induction paths y with
    | refl => exact ⟨0,.start⟩
    | tail _ e ih =>
      obtain ⟨n,g⟩ := ih
      exact ⟨_,g.step e⟩
  let r := fun y => Nat.find (reach y)
  have choose (y : U) : ∃ t q : A.Flag, A.pins.owner t = y ∧
      A.pins.point t = A.pins.point q ∧
      (y ≠ root → r (A.pins.owner q) < r y ∧ First (A.list y) (f y) t.2.val) := by
    by_cases a : y = root
    · obtain ⟨z,hz,_⟩ := (A.ring y).rich 0 0
      let g : A.Flag := ⟨y,z,hz⟩
      exact ⟨g,g,rfl,rfl,fun h => (h a).elim⟩
    have g : Steps J root y (r y) := Nat.find_spec (reach y)
    generalize eq : r y = n at g ⊢
    cases g with
    | start => exact (a rfl).elim
    | @step x _ k prev e =>
      obtain ⟨t,q,h₁,h₂,h₃,h₄⟩ := move A f e
      exact ⟨t,q,h₁,h₃,fun _ => ⟨by rw [h₂]; exact Nat.lt_succ_of_le (Nat.find_min' (reach x) prev),h₄⟩⟩
  choose t q h g j using choose
  exact ⟨⟨root,r,A.pins.owner ∘ q,t,q,h,fun _ => rfl,g,fun y b => (j y b).1⟩,
    rfl,fun y b => (j y b).2⟩

theorem prototype (root : U)
    (paths : ∀ y, ReflTransGen (Entry A.graph A.list A.joint f) root y)
    (w : U → ℝ) (b : U → V2 → ℝ) (g : A.Budgets w b)
    (fit : ∀ y, PatternFit (A.list y) (A.scale y) (w y) (b y) (f y)) :
    ∃ P : A.pins.Ancestry, P.root = root ∧
      A.Scaled (real2 ∘ A.place f) ∧ Pins.Prototype P (A.place f) w := by
  obtain ⟨P,h,a⟩ := ancestry A f root paths
  exact ⟨P,h,A.prototype w b P f g a fit⟩

end VertexDecision.Universal.Travel
