import VertexDecision.OrientedBelt
import VertexDecision.OrientedMountGrowth
import VertexDecision.DiskInstall

noncomputable section
namespace VertexDecision.Cap.Plates
open Flare Outline DiskSection
open scoped Classical

variable {U K B R V T : Type} {r : T} [Fintype T] [Fintype R]
variable (A : Plates U K B R) (L : Outline V T A.Label)
    (agree : ∀ w, L.succ w = A.walk w) (sel : Nonroot r → Fin 3)
    (ord : Ordinary A.Label sel → Bool) (chart : Chart A.Label sel)
    (count : Fintype.card T + 2 = Fintype.card (Option A.Label))

local notation "C" => A.bands L agree
local notation "E" => shellEquiv (U := U) A.special sel
local notation "upperDeck" => L.deck A.special sel ord chart count C
local notation "Use" => L.shellUses A.special sel ord chart C count
local notation "Adj" => L.shellEdge A.special sel ord chart C count

def pointsUp (D : Direction Use Adj) (w : Option A.Label) :=
  D.forward (E (.inr (.inr w))) (.inr ((C).floor w)) (.inl (L.ridge sel w))

variable {A L agree sel ord chart count}

theorem level (D : Direction Use Adj) (w v : Option A.Label) :
    A.pointsUp L agree sel ord chart count D w ↔ A.pointsUp L agree sel ord chart count D v :=
  Walls.rise_all upperDeck C E D (L.cycle w v)

theorem normalize (D : Direction Use Adj) (b : Prop) :
    ∃ D' : Direction Use Adj, ∀ w, A.pointsUp L agree sel ord chart count D' w ↔ b := by
  by_cases e : A.pointsUp L agree sel ord chart count D none ↔ b
  · exact ⟨D,fun w => (level D w none).trans e⟩
  refine ⟨D.flip,fun w => (level D.flip w none).trans ?_⟩
  change (¬ A.pointsUp L agree sel ord chart count D none) ↔ b
  tauto

theorem bottom_direction (D : Direction Use Adj) (x : R) :
    (A.pointsUp L agree sel ord chart count D none ↔
      D.forward (.inl (.inl (A.owner x))) (.inr (A.point x)) (.inr (A.point (A.along x)))) ∧
    Adj (.inr (A.point x)) (.inr (A.point (A.along x))) := by
  let w := A.mark.symm (x,0)
  have a : (C).floor w = A.point x := by
    change A.ground (A.mark w) = _
    rw [show A.mark w = _ from A.mark.apply_symm_apply (x,0)]
    rfl
  have z : (C).floor (L.perm w) = A.point (A.along x) := by
    change A.ground (A.mark (L.succ w)) = _
    rw [agree,A.marked,show A.mark w = _ from A.mark.apply_symm_apply (x,0)]
    rfl
  have h : Walls.side L.perm (C).floor w := by
    unfold Walls.side
    rw [a,z]
    exact (A.side_ne x).symm
  have u : (C).plate (A.owner x) ((C).floor w) := by rw [a]; exact A.seen _
  have v : (C).plate (A.owner x) ((C).floor (L.perm w)) := by rw [z]; exact A.next_use _
  rw [← a,← z]
  exact ⟨(level D none w).trans (Walls.rise_plate upperDeck C E D h u v),Walls.across upperDeck C h⟩

omit [Fintype R] [Fintype T] in
theorem host_index (i : Bool) :
    E (.inr (.inr (host A.special i A.special))) =
      .inl (coreStart (splitEdge A.special sel) (.inr i)) := by
  cases i <;> simp [shellEquiv,number,wallIndex,exchange,coreStart,splitEdge,host,Shell.firstWall,Shell.filler]

theorem wall_direction (D : Direction Use Adj) (i : Bool) :
    let w := host A.special i A.special
    let f := Sum.inl (coreStart (U := U) (splitEdge A.special sel) (.inr i))
    (A.pointsUp L agree sel ord chart count D none ↔
      D.forward f (.inr ((C).floor w)) (.inl (L.ridge sel w))) ∧
    Adj (.inr ((C).floor w)) (.inl (L.ridge sel w)) ∧
    Use f (.inr ((C).floor w)) ∧ Use f (.inl (L.ridge sel w)) ∧
    Use f (.inl (L.ridge sel (L.succ w))) := by
  intro w f
  have t : E (.inr (.inr w)) = f := host_index i
  rw [← t]
  have u := Walls.lower_inc upperDeck C E w
  exact ⟨level D none w,Walls.upright upperDeck C w,u.1,u.2.2⟩

end VertexDecision.Cap.Plates
